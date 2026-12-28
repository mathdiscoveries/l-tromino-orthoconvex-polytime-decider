"""Hermetic exact computations for 'A polynomial-time decider and tiling
constructor for L-tromino tilings of defect-free orthogonally convex
regions'.

Run from this directory: `python3 compute.py`.
Declared inputs: `data/orthoconvex_tables.json.gz` (archived seam
certificate), `data/lean-sources.sha256` (manifest of every Lean source),
`data/lean-receipt.json` (kernel receipt), `data/census-tables-D2C.md` (two
tables of the archived review), `data/mutant-receipt-D2C.json` (its receipt
for the planted mutants), and
`trust-boundary.json`. Every other number is derived from first principles.

Blocks (each includes `Emitter.check` assertions):
  0. The Section 1 pythonbox, verbatim: a concise mirror of the Lean sweep
     decider (block-label order, deduplicated frontier states).
  1. The 8-column seam closure, computed twice: by a direct bitmask
     implementation and by the certificate format of `orthoconvex_bands.py`,
     whose canonical JSON must equal the archived certificate byte-for-byte.
  2. The hand benchmarks H1--H6.
  3. Exhaustive censuses of the nonempty orthogonally convex regions that
     fit in a 3 x 4 and a 5 x 5 box, counted once per translation class
     (least row and column 0, orientation kept). Each class is decided
     twice (exact-cover search and the Section 1 sweep). For the 5 x 5 box
     the four counts per area are compared with the archived table, and
     the counts with the empty region and of the distinct subsets of the
     fixed box (each class weighted by its placements) are emitted. On the
     3 x 4 box both conventions are checked against a direct scan of all
     2^12 subsets.
  4. The 5,712-cell bulge: an explicit tiling, both seam-deletion rules,
     and the breadth-first radius of the face-augmented triangulation and
     the largest bag size of the reference decomposition (the tree
     conditions of that decomposition are not tested here).
  5. Lean source counts, the kernel receipt's sanity tests, and the
     archived suite totals and planted-mutant receipt.
"""

# Standard Library
from collections import deque
from functools import lru_cache
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path
import re

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
DATA = HERE / 'data'


# --------------------------------------------------------------------------
# Block 0: the Section 1 pythonbox, verbatim (lines match the box in order).
# --------------------------------------------------------------------------
def solve(rows):  # rows[r] = (l_r, u_r)
    R = {(r, c) for r, (l, u) in enumerate(rows)
         for c in range(l, u + 1)}
    def label(r, c):  # Lean blockLabel
        l, u = rows[r]
        return max((l + 3) // 8, min(c, u - 3) // 8)
    order = sorted(R, key=lambda p: (label(*p), *p))
    pos = {p: i for i, p in enumerate(order)}
    F = {}  # first sweep index -> later indices
    for r, c in {(r - a, c - b) for r, c in R
                 for a in (0, 1) for b in (0, 1)}:
        sq = [(r,c), (r,c+1), (r+1,c), (r+1,c+1)]
        for q in sq:
            P = [p for p in sq if p != q]
            if all(p in R for p in P):
                k = sorted(pos[p] for p in P)
                F.setdefault(k[0], []).append(k[1:])
    states = {frozenset()}
    for i in range(len(order)):
        nxt = set()
        for S in states:
            if i in S:
                nxt.add(S - {i})
                continue
            for a, b in F.get(i, []):
                if a not in S and b not in S:
                    nxt.add(S | {a, b})
        states = nxt
    return frozenset() in states


def box_snippet() -> None:
    assert solve([(1,2),(0,2),(1,1)])          # H1
    assert solve([(1,2),(0,3),(1,3)])          # H2
    assert not solve([(1,1),(0,3),(0,2),(2,2)])
    assert not solve([(0,1),(0,1),(1,3),(1,4),(3,3)])


def sweep_peak(rows) -> int:
    """Largest deduplicated state table of the Section 1 sweep."""
    R = cells_of(rows)

    def label(r, c):
        l, u = rows[r]
        return max((l + 3) // 8, min(c, u - 3) // 8)

    order = sorted(R, key=lambda p: (label(*p), *p))
    pos = {p: i for i, p in enumerate(order)}
    first = {}
    for tri in l_trominoes(R):
        k = sorted(pos[p] for p in tri)
        first.setdefault(k[0], set()).add(tuple(k[1:]))
    states = {frozenset()}
    peak = 1
    for i in range(len(order)):
        nxt = set()
        for S in states:
            if i in S:
                nxt.add(S - {i})
                continue
            for a, b in first.get(i, ()):
                if a not in S and b not in S:
                    nxt.add(S | {a, b})
        states = nxt
        peak = max(peak, len(states))
    return peak


# --------------------------------------------------------------------------
# Block 1: the 8-column seam closure.
# --------------------------------------------------------------------------
def collar_tiles(width: int, seam_left: int):
    """(current-row mask, next-row mask) of every L in the strip."""
    all_t, sealed_t = [], []
    for c in range(width - 1):
        sq = [(0, c), (0, c + 1), (1, c), (1, c + 1)]
        for drop in range(len(sq)):
            pts = [sq[i] for i in range(len(sq)) if i != drop]
            cur = sum(1 << col for r, col in pts if r == 0)
            nxt = sum(1 << col for r, col in pts if r == 1)
            all_t.append((cur, nxt))
            if c != seam_left:
                sealed_t.append((cur, nxt))
    return all_t, sealed_t


def row_relation(tiles, shape: int, u: int) -> int:
    """Bitmask of every next-row profile v with (u, v) in the relation."""
    if u & ~shape:
        return 0
    out = 0
    stack = [(shape ^ u, 0)]
    seen = set(stack)
    while stack:
        rem, nxt = stack.pop()
        if not rem:
            out |= 1 << nxt
            continue
        low = rem & -rem
        for cm, nm in tiles:
            if cm & low and cm & rem == cm and not nm & nxt:
                st = (rem ^ cm, nxt | nm)
                if st not in seen:
                    seen.add(st)
                    stack.append(st)
    return out


def step_set(states: int, table) -> int:
    out = 0
    while states:
        low = states & -states
        out |= table[low.bit_length() - 1]
        states ^= low
    return out


def transpose_rows(rows):
    out = [0] * len(rows)
    for i, mask in enumerate(rows):
        while mask:
            low = mask & -mask
            out[low.bit_length() - 1] |= 1 << i
            mask ^= low
    return out


def direct_closure(width: int, cap: int):
    """Forward/reverse cap frontiers (each family pooled over all
    singletons), nonempty middle pairs and terminal checks."""
    n_prof = 1 << width
    full = n_prof - 1
    edge_bits = (1, 1 << (width - 1))
    shapes = [full, full ^ edge_bits[0], full ^ edge_bits[1],
              full ^ edge_bits[0] ^ edge_bits[1]]
    all_t, sealed_t = collar_tiles(width, width // 2 - 1)
    rel_t = [[row_relation(all_t, m, u) for u in range(n_prof)]
             for m in shapes]
    rel_s = [[row_relation(sealed_t, m, u) for u in range(n_prof)]
             for m in shapes]
    rel_r = [transpose_rows(t) for t in rel_t]

    def caps(rels):
        states = {1 << u for u in range(n_prof)}
        for _ in range(cap):
            states = {step_set(s, t) for s in states for t in rels} - {0}
        return states

    fwd, rev = caps(rel_t), caps(rel_r)
    pairs = {(p, p) for p in fwd}
    wave = set(pairs)
    new_by_len = [len(wave)]
    while wave:
        nxt = set()
        for u, v in wave:
            for t, s in zip(rel_t, rel_s):
                a = step_set(u, t)
                if a:
                    nxt.add((a, step_set(v, s)))
        wave = nxt - pairs
        pairs |= wave
        new_by_len.append(len(wave))
    violations = sum(1 for u, v in pairs for q in rev
                     if u & q and not v & q)
    sub_ok = all(not v & ~u for u, v in pairs)
    return {
        'shapes': shapes,
        'rel_t': rel_t,
        'rel_s': rel_s,
        'fwd': fwd,
        'rev': rev,
        'pairs': pairs,
        'new_by_len': new_by_len,
        'checks': len(pairs) * len(rev),
        'violations': violations,
        'sub_ok': sub_ok,
    }


def bands_relations(width: int, shapes, sealed: bool):
    """Relations in the archived `orthoconvex_bands.py` format."""
    by_bit = [[] for _ in range(width)]
    for i in range(width - 1):
        if sealed and i == width // 2 - 1:
            continue
        square = [(r, c) for r in (0, 1) for c in (i, i + 1)]
        for tile in combinations(square, 3):
            a = sum(1 << c for r, c in tile if r == 0)
            b = sum(1 << c for r, c in tile if r == 1)
            for r, c in tile:
                if r == 0:
                    by_bit[c].append((a, b))

    @lru_cache(None)
    def complete(free):
        if not free:
            return frozenset({0})
        i = (free & -free).bit_length() - 1
        out = set()
        for a, b in by_bit[i]:
            if a & free == a:
                out.update(v | b for v in complete(free ^ a) if not v & b)
        return frozenset(out)

    n_prof = 1 << width
    return [[sum(1 << v for v in complete(shape ^ u))
             if not u & ~shape else 0 for u in range(n_prof)]
            for shape in shapes]


def certificate_bytes(width: int, cap: int, shapes) -> tuple[bytes, dict]:
    """Rebuild the canonical certificate JSON exactly as archived."""
    raw = bands_relations(width, shapes, False)
    closed = bands_relations(width, shapes, True)
    ends_rel = [transpose_rows(row) for row in raw]

    def cap_sets(rels):
        states = {1 << i for i in range(1 << width)}
        for _ in range(cap):
            states = {step_set(s, t) for s in states for t in rels} - {0}
        return states

    starts, ends = cap_sets(raw), cap_sets(ends_rel)
    seen, wave, counts = set(), {(s, s) for s in starts}, []
    while wave:
        counts.append(len(wave))
        seen.update(wave)
        nxt = set()
        for u, v in wave:
            for t, s in zip(raw, closed):
                a = step_set(u, t)
                if a:
                    nxt.add((a, step_set(v, s)))
        wave = nxt - seen
    data = {
        'width': width, 'cap_rows': cap, 'row_shapes': shapes,
        'unrestricted': raw, 'sealed': closed,
        'prefix_frontiers': sorted(starts),
        'suffix_frontiers': sorted(ends),
        'middle_pairs': [list(p) for p in sorted(seen)],
        'new_pairs_by_length': counts,
    }
    blob = json.dumps(data, sort_keys=True, separators=(',', ':'))
    return blob.encode('ascii'), data


# --------------------------------------------------------------------------
# Blocks 2-3: hand benchmarks and exhaustive box censuses.
# --------------------------------------------------------------------------
def cells_of(rows):
    return frozenset((r, c) for r, (a, b) in enumerate(rows)
                     for c in range(a, b + 1))


def l_trominoes(cells):
    out = set()
    for r, c in {(r - a, c - b) for r, c in cells for a in (0, 1)
                 for b in (0, 1)}:
        sq = [(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)]
        for q in sq:
            tri = frozenset(p for p in sq if p != q)
            if tri <= cells:
                out.add(tri)
    return out


@lru_cache(None)
def exact(cells: frozenset) -> bool:
    """Independent exact-cover search on the least remaining cell."""
    if not cells:
        return True
    if len(cells) % 3:
        return False
    r, c = min(cells)
    for y, x in ((r, c), (r - 1, c), (r, c - 1), (r - 1, c - 1)):
        square = {(y, x), (y + 1, x), (y, x + 1), (y + 1, x + 1)} & cells
        for tri in combinations(sorted(square), 3):
            if (r, c) in tri and exact(cells.difference(tri)):
                return True
    return False


def box_regions(height: int, width: int):
    """Row-interval lists of every orthogonally convex region whose
    bounding box fits in `height` x `width` (translated to (0, 0))."""
    intervals = [(a, b) for a in range(width) for b in range(a, width)]
    out = []

    def col_convex(rows):
        for c in range(width):
            hit = [r for r, (a, b) in enumerate(rows) if a <= c <= b]
            if hit and hit[-1] - hit[0] + 1 != len(hit):
                return False
        return True

    def grow(rows):
        if min(a for a, _ in rows) == 0 and col_convex(rows):
            out.append(tuple(rows))
        if len(rows) == height:
            return
        pa, pb = rows[-1]
        for a, b in intervals:
            if a <= pb and pa <= b:
                grow(rows + [(a, b)])

    for iv in intervals:
        grow([iv])
    return out


def is_monotone(xs, sign: int) -> bool:
    return all(sign * (y - x) >= 0 for x, y in zip(xs, xs[1:]))


def is_skew(rows) -> bool:
    """Skew shape up to the 8 dihedral symmetries: both row boundaries
    move monotonically in the same direction."""
    left = [a for a, _ in rows]
    right = [b for _, b in rows]
    return any(is_monotone(left, s) and is_monotone(right, s)
               for s in (1, -1))


def census(height: int, width: int):
    """Decide every translation class of `box_regions` twice."""
    regions = box_regions(height, width)
    by_area = {}
    mismatches = 0
    flags = []
    for rows in regions:
        cells = cells_of(rows)
        ok = exact(cells)
        flags.append(ok)
        if solve(list(rows)) != ok:
            mismatches += 1
        skew = is_skew(rows)
        row = by_area.setdefault(len(cells), [0, 0, 0, 0])
        row[0] += 1
        row[1] += ok
        row[2] += not skew
        row[3] += ok and not skew
    return regions, by_area, mismatches, flags


def placements(rows, height: int, width: int) -> int:
    """Translates of a normalized region inside the fixed box."""
    return (height - len(rows) + 1) * (width - max(b for _, b in rows))


def is_orthoconvex(cells) -> bool:
    """Direct test of Definition 2 on a nonempty cell set."""
    for axis in (0, 1):
        lines = {}
        for p in cells:
            lines.setdefault(p[axis], []).append(p[1 - axis])
        if any(max(v) - min(v) + 1 != len(v) for v in lines.values()):
            return False
    start = next(iter(cells))
    seen, todo = {start}, [start]
    while todo:
        r, c = todo.pop()
        for q in ((r + 1, c), (r - 1, c), (r, c + 1), (r, c - 1)):
            if q in cells and q not in seen:
                seen.add(q)
                todo.append(q)
    return len(seen) == len(cells)


def subset_scan(height: int, width: int):
    """All nonempty orthogonally convex subsets of the fixed box: their
    number, how many are tileable, and their translation classes."""
    box = [(r, c) for r in range(height) for c in range(width)]
    count = tileable = 0
    classes = set()
    for mask in range(1, 1 << len(box)):
        cells = frozenset(p for i, p in enumerate(box) if mask >> i & 1)
        if not is_orthoconvex(cells):
            continue
        count += 1
        tileable += exact(cells)
        r0 = min(r for r, _ in cells)
        c0 = min(c for _, c in cells)
        classes.add(frozenset((r - r0, c - c0) for r, c in cells))
    return count, tileable, classes


# --------------------------------------------------------------------------
# Block 4: the bulge, deletion rules, and the reference decomposition.
# --------------------------------------------------------------------------
def is_l(tile) -> bool:
    rs = {r for r, _ in tile}
    cs = {c for _, c in tile}
    return (len(tile) == 3 and max(rs) - min(rs) == 1
            and max(cs) - min(cs) == 1)


def block_tiling(cells, rows):
    """Explicit tiling: each 3 x 2 block holds two L-trominoes."""
    tiles = []
    r = 0
    while r < len(rows):
        a, b = rows[r]
        h = 1
        while r + h < len(rows) and rows[r + h] == (a, b):
            h += 1
        assert h % 3 == 0 and (b - a + 1) % 2 == 0
        for y in range(r, r + h, 3):
            for x in range(a, b + 1, 2):
                tiles.append({(y, x), (y, x + 1), (y + 1, x)})
                tiles.append({(y + 1, x + 1), (y + 2, x), (y + 2, x + 1)})
        r += h
    covered = set()
    for t in tiles:
        assert is_l(t) and not covered & t
        covered |= t
    return tiles, covered == set(cells)


def collar_deleted_edges(cells, width: int, window: tuple[int, int]):
    lo, hi = window
    edges, seams = 0, set()
    for r, c in cells:
        x = c + 1
        if x % width == 0 and (r, x) in cells:
            j = x // width
            if all((y, z) in cells for y in range(r - lo, r + hi)
                   for z in range(x - width // 2, x + width // 2)):
                edges += 1
                seams.add(j)
    return edges, len(seams)


DIRECTIONS = ((0, 1), (-1, 0), (0, -1), (1, 0))


def restricted(cells, boundary: int, width: int):
    """Transcribed from `orthoconvex_graph.restricted` (delta rule)."""
    cells = sorted(set(cells))
    index = {site: i for i, site in enumerate(cells)}
    grid = [[index[(r + dr, c + dc)] for dr, dc in DIRECTIONS
             if (r + dr, c + dc) in index] for r, c in cells]
    near = {i for i, ns in enumerate(grid) if len(ns) < len(DIRECTIONS)}
    wave = near.copy()
    for _ in range(1, boundary):
        if not wave:
            break
        wave = {v for u in wave for v in grid[u]} - near
        near.update(wave)
    neighbours = [[] for _ in cells]
    removed, seams = 0, set()
    origin = min(c for r, c in cells)
    for u, (r, c) in enumerate(cells):
        for v in grid[u]:
            y, x = cells[v]
            seam = y == r and (max(c, x) - origin) % width == 0
            if seam and u not in near and v not in near:
                removed += int(u < v)
                seams.add(max(c, x))
            else:
                neighbours[u].append(v)
    return cells, neighbours, removed, len(seams)


def faces(cells, neighbours):
    """Transcribed from `orthoconvex_graph.faces`."""
    darts = [(u, v) for u, ns in enumerate(neighbours) for v in ns]
    index = {edge: i for i, edge in enumerate(darts)}
    following = []
    for u, v in darts:
        ns = neighbours[v]
        following.append(index[v, ns[ns.index(u) - 1]])
    face = [-1] * len(darts)
    areas = []
    for seed in range(len(darts)):
        if face[seed] != -1:
            continue
        i = seed
        area = 0
        while face[i] == -1:
            face[i] = len(areas)
            u, v = darts[i]
            r, c = cells[u]
            y, x = cells[v]
            area += r * x - c * y
            i = following[i]
        areas.append(area)
    return darts, index, following, face, areas.index(min(areas))


def decomposition(cells, neighbours):
    """Transcribed from `orthoconvex_graph.decomposition`: BFS radius of
    the face-augmented triangulation and the largest closed bag."""
    darts, index, following, face, outer = faces(cells, neighbours)
    before = {v: i for i, v in enumerate(following)}
    count = len(cells)
    primal = [[] for _ in range(count + max(face) + 1)]
    for i, (u, v) in enumerate(darts):
        if u < v:
            primal[u].append(v)
            primal[v].append(u)
        primal[u].append(count + face[i])
        primal[count + face[i]].append(u)
    root = count + outer
    parent = {root: None}
    depth = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in primal[u]:
            if v not in parent:
                parent[v] = u
                depth[v] = depth[u] + 1
                queue.append(v)
    assert len(parent) == len(primal)
    radius = max(depth.values())
    biggest = 0
    for i, (u, v) in enumerate(darts):
        paths = set()
        for x in (u, v, count + face[i]):
            while x is not None and x not in paths:
                paths.add(x)
                x = parent[x]
        base = {x for x in paths if x < count}
        bag = base | {w for y in base for w in neighbours[y]}
        biggest = max(biggest, len(bag))
    return radius, biggest


# --------------------------------------------------------------------------
# Block 5: archived Lean and review records.
# --------------------------------------------------------------------------
def md_int(text: str) -> int:
    return int(text.replace(',', ''))


def main() -> None:
    e = Emitter()

    # Block 0 --------------------------------------------------------------
    box_snippet()
    e.check('box_snippet', True, 'Section 1 pythonbox asserts pass')

    # Block 1 --------------------------------------------------------------
    width = len('01234567')
    cap = width + width // 2
    cl = direct_closure(width, cap)
    shapes = cl['shapes']
    blob, cert = certificate_bytes(width, cap, shapes)
    archived = gzip.decompress((DATA / 'orthoconvex_tables.json.gz')
                               .read_bytes())
    e.check('certificate_bit_identical', blob == archived,
            'regenerated canonical JSON equals the archived certificate')
    e.check('two_closures_agree',
            cert['new_pairs_by_length'] == cl['new_by_len'][:-1]
            and {tuple(p) for p in cert['middle_pairs']} == cl['pairs']
            and cert['prefix_frontiers'] == sorted(cl['fwd'])
            and cert['suffix_frontiers'] == sorted(cl['rev'])
            and cert['unrestricted'] == cl['rel_t']
            and cert['sealed'] == cl['rel_s'])
    e.check('closure_no_violation', cl['violations'] == 0)
    e.check('closure_v_subset_u', cl['sub_ok'])
    e.check('closure_ends_with_zero', cl['new_by_len'][-1] == 0)
    n_prof = 1 << width
    e.emit('width', width, note='input_param:collar width (columns)')
    e.emit('n_profiles', n_prof, note='Profiles 2^width')
    e.emit('mask_max', n_prof - 1, note='Largest profile mask')
    for name, m in zip(('both', 'left', 'right', 'none'), shapes):
        e.emit(f'mask_{name}', m, note='Collar row shape mask')
    e.emit('n_fwd', len(cl['fwd']), note='Nonempty forward cap frontiers, pooled over all u_0')
    e.emit('n_rev', len(cl['rev']), note='Nonempty reverse cap frontiers, pooled over all v_f')
    e.emit('n_pairs', len(cl['pairs']), note='Nonempty middle pairs of the closure')
    e.emit('n_checks', cl['checks'], note='Terminal checks')
    e.emit('n_violations', cl['violations'], note='Terminal violations')
    nbl = cl['new_by_len']
    for k, v in enumerate(nbl):
        e.emit(f'new_len{k}', v, note='New pairs at middle length',
               auxiliary=True)
    e.emit('sat_len', len(nbl) - 2, note='Last length adding pairs')
    e.emit('zero_len', len(nbl) - 1, note='First length adding none')
    e.emit('peak_new', max(nbl), note='Largest wave')
    e.emit('peak_len', nbl.index(max(nbl)), note='Length of largest wave')
    e.emit('json_bytes', len(blob), note='Canonical certificate bytes')
    e.emit('json_sha_head', hashlib.sha256(blob).hexdigest()[:len('01234567')],
           tex=hashlib.sha256(blob).hexdigest()[:len('01234567')],
           note='SHA-256 prefix of the canonical JSON', auxiliary=True)
    e.emit('n_tiles_t', len(collar_tiles(width, width // 2 - 1)[0]),
           note='L placements in the strip', auxiliary=True)

    # Block 2 --------------------------------------------------------------
    hand = [
        ('H1', [(1, 2), (0, 2), (1, 1)], True),
        ('H2', [(1, 2), (0, 3), (1, 3)], True),
        ('H3', [(1, 2), (0, 3), (0, 3), (1, 2)], True),
        ('H4', [(1, 1), (0, 2), (1, 1)], False),
        ('H5', [(1, 1), (0, 3), (0, 2), (2, 2)], False),
        ('H6', [(0, 1), (0, 1), (1, 3), (1, 4), (3, 3)], False),
    ]
    hand_ok = all(exact(cells_of(rows)) == want == solve(rows)
                  for _, rows, want in hand)
    e.check('hand_suite', hand_ok, 'H1-H6 by search and by sweep')
    e.check('hand_non_skew', not any(is_skew(rows) for _, rows, _ in hand))
    areas = {name: len(cells_of(rows)) for name, rows, _ in hand}
    for name in ('H1', 'H2', 'H5', 'H6'):
        e.emit(f'area_{name}', areas[name], note=f'Area of {name}')
    e.emit('hand_n', len(hand), note='Hand benchmarks')
    e.emit('hand_pos', sum(w for _, _, w in hand), note='Tileable hand')
    h5 = cells_of(hand[4][1])
    h5_l = l_trominoes(h5)
    single = sorted(p for p in h5 if sum(p in t for t in h5_l) == 1)
    forced = [t for t in h5_l if single[0] in t][0]
    rest = h5 - forced
    strand = [p for p in rest if not any(p in t and t <= rest for t in h5_l)]
    e.check('h5_strand_unique', len(strand) == 1)
    e.emit('h5_strand_r', strand[0][0], note='H5 stranded row')
    e.emit('h5_strand_c', strand[0][1], note='H5 stranded column')
    h6 = cells_of(hand[5][1])
    h6_l = l_trominoes(h6)
    e.emit('h6_min_cover', min(sum(p in t for t in h6_l) for p in h6),
           note='Least number of Ls through an H6 cell')

    # Block 3 --------------------------------------------------------------
    small_h, small_w = len('abc'), len('abcd')
    small, small_area, small_mm, small_ok = census(small_h, small_w)
    e.check('census_3x4_agree', small_mm == 0)
    scan_n, scan_tile, scan_classes = subset_scan(small_h, small_w)
    e.check('translation_classes_3x4',
            scan_classes == {cells_of(rows) for rows in small},
            'direct subset scan finds exactly the enumerated classes')
    e.check('fixed_box_weighting_3x4',
            scan_n == sum(placements(rows, small_h, small_w)
                          for rows in small)
            and scan_tile == sum(placements(rows, small_h, small_w)
                                 for rows, ok in zip(small, small_ok)
                                 if ok),
            'placement weighting equals the direct subset count')
    e.check('empty_region_tileable', exact(frozenset()) and solve([]))
    e.emit('box3', len('abc'), note='input_param:small box rows')
    e.emit('box4', len('abcd'), note='input_param:small box columns')
    e.emit('n_3x4', len(small),
           note='Nonempty translation classes in the 3 x 4 box')
    e.emit('n_3x4_tile', sum(v[1] for v in small_area.values()),
           note='Tileable 3 x 4 regions')
    e.emit('n_3x4_div3', sum(v[0] for a, v in small_area.items()
                             if a % 3 == 0),
           note='3 x 4 regions with area divisible by 3')
    e.emit('mm_3x4', small_mm, note='Search vs sweep mismatches (3 x 4)')

    side = len('abcde')
    big, big_area, big_mm, big_ok = census(side, side)
    e.check('census_5x5_agree', big_mm == 0)
    totals = [sum(v[i] for v in big_area.values()) for i in range(4)]
    fixed = sum(placements(rows, side, side) for rows in big)
    fixed_tile = sum(placements(rows, side, side)
                     for rows, ok in zip(big, big_ok) if ok)
    e.emit('n_5x5_empty', totals[0] + 1,
           note='5 x 5 translation classes including the empty region')
    e.emit('n_5x5_tile_empty', totals[1] + 1,
           note='Tileable 5 x 5 classes including the empty region')
    e.emit('n_5x5_fixed', fixed,
           note='Nonempty orthoconvex subsets of the fixed 5 x 5 box')
    e.emit('n_5x5_fixed_tile', fixed_tile,
           note='Tileable nonempty subsets of the fixed 5 x 5 box')
    e.emit('n_5x5_fixed_empty', fixed + 1,
           note='Orthoconvex subsets of the fixed 5 x 5 box with empty')
    e.emit('box5', side, note='input_param:large box side')
    e.emit('n_5x5', totals[0],
           note='Nonempty translation classes in the 5 x 5 box')
    e.emit('n_5x5_tile', totals[1], note='Tileable 5 x 5 regions')
    e.emit('n_5x5_ns', totals[2], note='Non-skew 5 x 5 regions')
    e.emit('n_5x5_ns_tile', totals[3], note='Non-skew tileable 5 x 5')
    e.emit('mm_5x5', big_mm, note='Search vs sweep mismatches (5 x 5)')
    e.check('mod3_untileable',
            all(v[1] == 0 for a, v in big_area.items() if a % 3))
    e.emit('max_area_5x5', max(big_area), note='Largest area in 5 x 5')
    for a in sorted(big_area):
        for i, tag in enumerate(('tot', 'tile', 'ns', 'nstile')):
            e.emit(f'a5_{a}_{tag}', big_area[a][i],
                   note='5 x 5 census by area', auxiliary=True)
    peak_states = max(sweep_peak(list(rows)) for rows in big)
    e.emit('peak_states_5x5', peak_states,
           note='Largest sweep state table over the 5 x 5 census')

    # The archived 5 x 5 table must match row by row.
    verdict = (DATA / 'census-tables-D2C.md').read_text(encoding='utf-8')
    rowpat = re.compile(r'^\| (\d+) \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) '
                        r'\| ([\d,]+) \| (\d+) \|$', re.M)
    archived_rows = {int(m.group(1)): [md_int(m.group(i))
                                       for i in range(2, 6)]
                     for m in rowpat.finditer(verdict)}
    e.check('archived_5x5_table_matches', archived_rows == big_area,
            'archived per-area 5 x 5 table equals recomputation')

    # Block 4 --------------------------------------------------------------
    edge = width // 2
    full_w = width * (width + 2)
    inner = (edge, full_w - 1 - edge)
    tall = width * (width + 1)
    short = len('abc')
    bulge_rows = ([inner] * short + [(0, full_w - 1)] * (tall - short * 2)
                  + [inner] * short)
    bulge = cells_of(bulge_rows)
    tiles, covers = block_tiling(bulge, bulge_rows)
    e.check('bulge_tiling_exact', covers)
    e.check('bulge_non_skew', not is_skew(bulge_rows))
    lo = width + width // 2 + 1
    win = (lo, lo)
    c_edges, c_seams = collar_deleted_edges(bulge, width, win)
    boundary = width * len('abcd')
    cells_b, ns_b, d_edges, d_seams = restricted(bulge, boundary, width)
    radius, bag = decomposition(cells_b, ns_b)
    e.emit('bulge_cells', len(bulge), note='Bulge area')
    e.emit('bulge_tiles', len(tiles), note='Tiles in the explicit tiling')
    e.emit('bulge_rows', len(bulge_rows), note='Bulge height')
    e.emit('collar_edges', c_edges, note='Edges deleted by the 26-row rule')
    e.emit('collar_seams', c_seams, note='Seams hit by the 26-row rule')
    e.emit('delta_edges', d_edges, note='Edges deleted by the delta rule')
    e.emit('delta_seams', d_seams, note='Seams hit by the delta rule')
    e.emit('bulge_radius', radius, note='Planar radius (reference)')
    e.emit('bulge_bag', bag, note='Largest bag (reference)')

    # Block 5 --------------------------------------------------------------
    manifest = {}
    for line in (DATA / 'lean-sources.sha256').read_text(
            encoding='utf-8').splitlines():
        digest, name = line.split(maxsplit=1)
        manifest[name.strip()] = digest
    trust = json.loads((HERE / 'trust-boundary.json').read_text(
        encoding='utf-8'))
    closure = trust['lean']['closure_hashes']
    e.check('closure_hashes_in_manifest',
            all(manifest.get(k) == v for k, v in closure.items()),
            'every trust-boundary closure hash equals the manifest')
    e.emit('lean_files', len(manifest), note='Lean source files')
    e.emit('lean_closure', len(closure), note='Modules in Verify closure')
    libs = sorted({k.split('/')[0].removesuffix('.lean') for k in closure})
    e.emit('lean_libs', len(libs), note='Libraries in the closure')
    receipt = json.loads((DATA / 'lean-receipt.json').read_text(
        encoding='utf-8'))
    san = receipt['sanity']
    e.check('lean_receipt_pass', receipt['status'] == 'PASS'
            and receipt['kernel_bound'] and san['ok']
            and not receipt['allow_native_decide'])
    pos, neg = int(san['positive_tests']), int(san['negative_tests'])
    e.emit('san_pos', pos, note='Positive sanity tests')
    e.emit('san_neg', neg, note='Negative sanity tests')
    e.emit('san_tot', pos + neg, note='Sanity tests')
    e.emit('core_defs', len(trust['core_definitions']),
           note='Box 1 core definitions', auxiliary=True)

    mut = json.loads((DATA / 'mutant-receipt-D2C.json').read_text(
        encoding='utf-8'))
    e.check('mutants_all_caught', mut['passed']
            and mut['mutants_caught'] == mut['mutants_total']
            and mut['clean_passed'] == mut['clean_total'])
    e.emit_ratio('mutants', mut['mutants_caught'], mut['mutants_total'],
                 sep='/', note='Planted mutants caught')
    e.emit('mutants_n', mut['mutants_total'], note='Planted mutants')

    def grab(pattern: str) -> list[int]:
        m = re.search(pattern, verdict)
        assert m, pattern
        return [md_int(g) for g in m.groups()]

    rnd = grab(r'\*\*Random non-skew\*\*[^|]*\| `(\d+)` \|'
               r'.*?\*\*`(\d+)` SAT, `(\d+)` UNSAT'
               r'.*?\*\*`(\d+)/(\d+)`\*\* within'
               r'.*?\*\*`(\d+)/(\d+)`\*\* PASS'
               r'.*?`max_rad = (\d+)`, `max_bag = (\d+)`')
    dee = grab(r'\*\*Deep-seam wide non-skew bulges\*\*[^|]*\| `(\d+)` \|'
               r'.*?\*\*`(\d+)\.\.(\d+)`\*\*'
               r'.*?\*\*`(\d+)` SAT, `(\d+)` UNSAT'
               r'.*?\*\*`(\d+)/(\d+)`\*\* within'
               r'.*?\*\*`(\d+)/(\d+)`\*\* PASS'
               r'.*?`max_rad = (\d+)`, `max_bag = (\d+)`')
    rseam = grab(r'`177\.\.3,932` \| `(\d+)\.\.(\d+)`')
    audits = [[md_int(g) for g in m] for m in re.findall(
        r'\*\*`(\d+)/(\d+)`\*\* PASS \(`max_rad', verdict)]
    e.check('decompositions_audited', len(audits) == 2
            and all(a == b for a, b in audits) and audits[1][0] == dee[0],
            'random and deep-bulge decomposition audits all pass')
    e.check('random_suite_consistent', rnd[1] + rnd[2] == rnd[0]
            and rnd[4] == rnd[0] and rnd[5] == rnd[6])
    e.check('deep_suite_consistent', dee[3] + dee[4] == dee[0]
            and dee[6] == dee[0] and dee[7] == dee[8])
    e.emit('suite_n', rnd[0] + dee[0], note='Large regions of the archived suites')
    e.emit('rand_n', rnd[0], note='Random non-skew regions')
    e.emit('deep_n', dee[0], note='Deep-seam bulges')
    e.emit('rand_sat', rnd[1], note='Random SAT')
    e.emit('deep_sat', dee[3], note='Deep-seam SAT')
    # `deleted_seams` in the archived C++ counts deleted horizontal edges.
    e.emit('rand_seam_lo', rseam[0], note='Random deleted edges (min)')
    e.emit('rand_seam_hi', rseam[1], note='Random deleted edges (max)')
    e.emit('deep_seam_lo', dee[1], note='Bulge deleted edges (min)')
    e.emit('deep_seam_hi', dee[2], note='Bulge deleted edges (max)')
    e.emit('rand_audit', audits[0][0],
           note='Random instances with an audited decomposition')
    e.emit('audit_n', audits[0][0] + audits[1][0],
           note='Audited planar decompositions')
    e.emit('in_cap', rnd[3] + dee[5], note='Reference runs within budget')
    e.emit('cell_checked', rnd[5] + dee[7], note='Cell-checked witnesses')
    e.emit('dual_rad', max(rnd[7], dee[9]),
           note='Largest radius over the audited decompositions')
    e.emit('dual_bag', max(rnd[8], dee[10]),
           note='Largest bag over the audited decompositions')
    e.save()


if __name__ == '__main__':
    main()
