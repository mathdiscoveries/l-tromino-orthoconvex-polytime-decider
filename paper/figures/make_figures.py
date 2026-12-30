#!/usr/bin/env python3
"""Generate the 4 publication-grade 300-DPI figures for
l-tromino-orthoconvex-polytime-decider. The hero is printed near its design
size. Figures 1–3 are reduced.

The page-1 hero is 6.5 in x 1.62 in (about 4.0:1, every font >= 8.5 pt so it
stays >= 8 pt at the 0.96 linewidth placement).  Its panel (b) counts the
nonempty middle pairs of ``compute.py``; its panel (c) counts the pairs that
the Lean kernel checks (``cert_NM`` in ``Seam/Valid.lean``), which are these
and the pair of empty sets.  The census counts of Figure 3(b) are nonempty
translation classes and its gold series is the tileable non-skew classes.
The closure and census series and selected architecture counts come from
``numbers.json``. Some labels, including the bulge size and cut count, are
literal.
``-o NAME`` regenerates one figure alone.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle
import numpy as np

FIG_DIR = Path(__file__).resolve().parent

NAVY = "#1B365D"
TEAL = "#0F766E"
GOLD = "#B45309"
CORAL = "#C0392B"
SLATE = "#475569"
LIGHT_TEAL = "#CCFBF1"
LIGHT_GOLD = "#FEF3C7"
LIGHT_CORAL = "#FEE2E2"
LIGHT_NAVY = "#EBF2F7"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "mathtext.fontset": "dejavusans",
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.85,
})

# The closure and census series and selected architecture counts come from
# numbers.json (the Lean kernel proves the seam lemma from a certificate of
# its own); some labels, including the bulge size and cut count, are literal.
VALS = json.loads((FIG_DIR.parent / "numbers.json").read_text())["values"]


def val(key: str) -> int:
    return int(str(VALS[key]["raw"]).replace(",", ""))


NEW_PAIRS = [val(f"new_len{k}") for k in range(val("zero_len") + 1)]
LENGTHS = list(range(len(NEW_PAIRS)))
CUM_PAIRS = list(np.cumsum(NEW_PAIRS))


def make_hero():
    """Page-1 hero: 6.5 in x 1.62 in (4.0:1), fonts 8.5-9.0 pt."""
    fig = plt.figure(figsize=(6.5, 1.62), dpi=300)
    title_kw = dict(fontsize=9.0, fontweight="bold", color=NAVY, pad=3)
    fs = 8.5

    # Panel (a): one 8-column collar, caps a and c, sealed middle word b.
    ax1 = fig.add_axes([0.008, 0.03, 0.272, 0.81])
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 10)
    ax1.axis("off")
    ax1.set_title("(a) Collar surgery", **title_kw)
    poly_x = [1.5, 8.5, 8.5, 9.7, 9.7, 8.2, 8.2, 1.8, 1.8, 0.3, 0.3, 1.5, 1.5]
    poly_y = [0.3, 0.3, 2.2, 2.2, 7.8, 7.8, 9.7, 9.7, 7.6, 7.6, 2.4, 2.4, 0.3]
    ax1.fill(poly_x, poly_y, facecolor="#F8FAFC", edgecolor=NAVY, lw=1.1,
             zorder=1)
    ax1.add_patch(Rectangle((2.0, 0.35), 6.0, 9.3, facecolor=LIGHT_GOLD,
                            edgecolor=GOLD, lw=0.85, alpha=0.85, zorder=2))
    ax1.add_patch(Rectangle((2.0, 2.75), 6.0, 4.5, facecolor=LIGHT_TEAL,
                            edgecolor=TEAL, lw=0.85, alpha=0.88, zorder=3))
    ax1.plot([5.0, 5.0], [2.75, 7.25], color=CORAL, lw=1.9, ls="--",
             zorder=4)
    ax1.plot([5.0, 5.0], [0.35, 2.75], color=GOLD, lw=1.1, zorder=4)
    ax1.plot([5.0, 5.0], [7.25, 9.65], color=GOLD, lw=1.1, zorder=4)
    cap_bbox = dict(boxstyle="round,pad=0.12", facecolor=LIGHT_GOLD,
                    edgecolor="none", alpha=0.98)
    ax1.text(5.0, 8.45, "12-row cap $c$", ha="center", va="center",
             fontsize=fs, fontweight="bold", color=GOLD, bbox=cap_bbox,
             zorder=6)
    ax1.text(5.0, 1.55, "12-row cap $a$", ha="center", va="center",
             fontsize=fs, fontweight="bold", color=GOLD, bbox=cap_bbox,
             zorder=6)
    ax1.text(5.0, 5.0, "$T(a)T(b)T(c)$\n$=T(a)S(b)T(c)$", ha="center",
             va="center", fontsize=fs, fontweight="bold", color=NAVY,
             linespacing=1.25,
             bbox=dict(boxstyle="round,pad=0.25", facecolor="white",
                       edgecolor=CORAL, lw=0.8), zorder=7)

    # Panel (b): saturation of the seam closure.
    ax2 = fig.add_axes([0.352, 0.25, 0.248, 0.59])
    ax2.bar(LENGTHS, NEW_PAIRS, width=0.68, color=TEAL, alpha=0.82,
            edgecolor=NAVY, lw=0.55)
    ax2b = ax2.twinx()
    ax2b.plot(LENGTHS, CUM_PAIRS, "-o", color=CORAL, lw=1.35, ms=2.4)
    last = LENGTHS[-1]
    ax2.plot([last - 0.5, last - 0.5], [0, 305], color=GOLD, ls=":", lw=1.0)
    ax2.text(-0.4, 425,
             f"{val('n_pairs'):,} pairs (0 at {val('zero_len')})",
             ha="left", va="top", fontsize=fs, fontweight="bold",
             color=CORAL,
             bbox=dict(boxstyle="round,pad=0.14", facecolor="white",
                       edgecolor=CORAL, lw=0.6, alpha=0.96), zorder=8)
    ax2.set_title(f"(b) Closure ({val('n_checks'):,} checks)", **title_kw)
    ax2.set_xlabel("Word length $|b|$", fontsize=fs, labelpad=1.2)
    ax2.set_ylabel("New", fontsize=fs, color=TEAL, labelpad=1.2)
    ax2b.set_ylabel("Cum.", fontsize=fs, color=CORAL, labelpad=1.2)
    ax2.set_xticks([0, 3, 6, 9, last])
    ax2.set_yticks([0, 150, 300])
    ax2b.set_yticks([0, 1000, 2000])
    ax2.tick_params(labelsize=fs, pad=1.0)
    ax2b.tick_params(labelsize=fs, colors=CORAL, pad=1.0)
    ax2.set_ylim(0, 450)
    ax2b.set_ylim(0, 2900)
    ax2.grid(alpha=0.22)

    # Panel (c): the three Lean libraries, one roomy line per box and
    # long arrows in the gaps between them.
    ax3 = fig.add_axes([0.690, 0.03, 0.302, 0.81])
    ax3.set_xlim(0.0, 10.0)
    ax3.set_ylim(0.0, 10.0)
    ax3.axis("off")
    ax3.set_title("(c) Pure-kernel Lean 4", **title_kw)
    h = 1.75
    boxes = [
        (8.05, LIGHT_GOLD, GOLD,
         rf"$\mathbf{{Seam}}$: {val('n_pairs') + 1:,} pairs (1 empty)"),
        (4.12, LIGHT_NAVY, NAVY, r"$\mathbf{Decide}$: frontier $\leq 1{,}964$"),
        (0.2, LIGHT_TEAL, TEAL, r"$\mathbf{Main}$: $t \leq 2^{3952}(n+1)^3$"),
    ]
    for y, fc, ec, label in boxes:
        ax3.add_patch(FancyBboxPatch((0.25, y), 9.5, h,
                                     boxstyle="round,pad=0.10", facecolor=fc,
                                     edgecolor=ec, lw=0.95))
        ax3.text(5.0, y + h / 2, label, ha="center", va="center",
                 fontsize=fs, color=NAVY)
    arrow = dict(arrowstyle="-|>,head_width=0.25,head_length=0.35", lw=1.2)
    ax3.annotate("", xy=(5.0, 6.02), xytext=(5.0, 7.90),
                 arrowprops=dict(arrow, color=GOLD))
    ax3.annotate("", xy=(5.0, 2.10), xytext=(5.0, 3.97),
                 arrowprops=dict(arrow, color=TEAL))

    out = FIG_DIR / "hero_orthoconvex_decider.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print("Wrote", out)


def make_architecture():
    """Architecture diagram (Figure 1, reduced in print; zero text overflow)."""
    fig, ax = plt.subplots(figsize=(8.4, 3.95), dpi=300)
    ax.set_xlim(0, 12.6)
    ax.set_ylim(0, 6.75)
    ax.axis("off")

    ax.text(6.3, 6.48, "Pure-Kernel Lean 4 Architecture and Checks (LTrominoOrthoconvexMain)",
            ha="center", va="center", fontsize=9.0, fontweight="bold", color=NAVY)

    def draw_box(x, y, w, h, title, lines, fc, ec):
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.12", facecolor=fc, edgecolor=ec, lw=1.1)
        ax.add_patch(p)
        ax.text(x + w / 2, y + h - 0.28, title, ha="center", va="center", fontsize=8.0, fontweight="bold", color=NAVY)
        ax.text(x + w / 2, y + (h - 0.44) / 2, "\n".join(lines), ha="center", va="center", fontsize=7.2, color=SLATE, linespacing=1.26)

    # Row 1: Seam, Surgery, Python Reference
    draw_box(0.15, 4.45, 3.85, 1.55, "Seam Closure (Seam)",
             ["8-col 4+4 collar relations T_m, S_m", "Prefix levels, middle pairs, suffix diffs", "seam: T(a)T(b)T(c) = T(a)S(b)T(c)"],
             LIGHT_GOLD, GOLD)
    draw_box(4.38, 4.45, 3.85, 1.55, "Collar Surgery (Decide)",
             ["collar_surgery, surgery, surgery_G", "Deletes deep seams (26-row window)", "Exact tileability on allowed Ls"],
             LIGHT_NAVY, NAVY)
    draw_box(8.60, 4.45, 3.85, 1.55, "Python Reference (Companion)",
             ["Solver, not public (bag <= 690)", f"Seam certificate JSON ({val('json_bytes'):,} B)", "5,712-cell bulge: 8 seam edges cut"],
             LIGHT_CORAL, CORAL)

    # Row 2: Width, Sweep DP, Sanity+Audit
    draw_box(0.15, 2.32, 3.85, 1.55, "Frontier Width (Decide)",
             ["sweepOrder via blockLabel (mod 8)", "sameBox (<= 28) + 2*121*6 cells", "frontier_card_le: <= 1,480 <= 1,964"],
             LIGHT_NAVY, NAVY)
    draw_box(4.38, 2.32, 3.85, 1.55, "Sweep DP (Decide + Witness)",
             ["sweep_sound/complete + Witness.Basic", "decide_sound, decide_complete", "steps_le: <= 2^3948 (h + n + 1)^3"],
             LIGHT_NAVY, NAVY)
    draw_box(8.60, 2.32, 3.85, 1.55, "Sanity.lean + Recorded Checks",
             [f"{val('san_tot')} Sanity tests ({val('san_pos')} pos, {val('san_neg')} neg)", "Statement audit: 3/3 claims exact", f"5x5: {val('n_5x5'):,} classes, {val('mm_5x5')} mismatches"],
             "#F1F5F9", SLATE)

    # Row 3: Main headline
    draw_box(0.55, 0.25, 11.50, 1.48, "LTrominoOrthoconvexMain.orthoconvex_polytime_decider (55 closure modules, 0 sorry)",
             ["For every duplicate-free list L : List (Z x Z) with Orthoconvex L.toFinset:",
              "(1) (solveCellsCost L).1.isSome = true <-> Tileable L.toFinset;  (2) witness satisfies ExactCover & IsTiling;",
              "(3) explicit step counter (solveCellsCost L).2 <= 2^3952 * (n + 1)^3   (100% pure-kernel Lean 4, std axioms)"],
             LIGHT_TEAL, TEAL)

    # Arrows (clean orthogonal/vertical, zero crossings)
    ax.annotate("", xy=(4.30, 5.22), xytext=(4.08, 5.22), arrowprops=dict(arrowstyle="->", color=GOLD, lw=1.45))
    ax.annotate("", xy=(2.08, 3.94), xytext=(5.50, 4.38), arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.4))
    ax.annotate("", xy=(6.30, 3.94), xytext=(6.30, 4.38), arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.4))
    ax.annotate("", xy=(4.30, 3.10), xytext=(4.08, 3.10), arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.45))
    ax.annotate("", xy=(3.50, 1.80), xytext=(2.40, 2.25), arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.45))
    ax.annotate("", xy=(6.30, 1.80), xytext=(6.30, 2.25), arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.45))
    ax.annotate("", xy=(10.52, 3.94), xytext=(10.52, 4.38), arrowprops=dict(arrowstyle="->", color=CORAL, lw=1.2, ls="--"))
    ax.annotate("", xy=(9.60, 1.80), xytext=(10.20, 2.25), arrowprops=dict(arrowstyle="->", color=SLATE, lw=1.2, ls="--"))

    out = FIG_DIR / "discovery_architecture.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print("Wrote", out)


def make_collar_and_examples():
    """Collar diagram & hand examples (Figure 2, reduced in print)."""
    fig = plt.figure(figsize=(8.2, 3.35), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.05, 1.32], wspace=0.14,
                          left=0.02, right=0.985, top=0.90, bottom=0.04)

    # Panel (a): 8-column collar geometry (cols 0..7, seam between 3 and 4)
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_xlim(-1.8, 9.9)
    ax1.set_ylim(-0.85, 10.3)
    ax1.axis("off")
    ax1.set_title("(a) Eight-column collar $[8j-4, 8j+3]$ & masks", fontsize=8.8, fontweight="bold", color=NAVY, pad=4)

    for c in range(8):
        for r in range(9):
            fc = "#E2E8F0" if c in (0, 7) else "#FFFFFF"
            if 2 <= r <= 6 and 1 <= c <= 6:
                fc = LIGHT_TEAL
            elif (r < 2 or r > 6) and 1 <= c <= 6:
                fc = LIGHT_GOLD
            ax1.add_patch(Rectangle((c, r), 1, 1, facecolor=fc, edgecolor="#94A3B8", lw=0.6))
    ax1.plot([4.0, 4.0], [0.0, 2.0], color=GOLD, lw=2.0)
    ax1.plot([4.0, 4.0], [7.0, 9.0], color=GOLD, lw=2.0)
    ax1.plot([4.0, 4.0], [2.0, 7.0], color=CORAL, lw=2.5, ls="--")
    for c in range(8):
        ax1.text(c + 0.5, -0.42, str(c), ha="center", va="center", fontsize=8.0, color=NAVY, fontweight="bold")
    ax1.text(4.0, 9.65, "6 fixed interior cols (1..6); seam 3|4 sealed in $b$",
             ha="center", va="center", fontsize=7.6, fontweight="bold", color=NAVY)
    ax1.text(-0.92, 8.0, "cap $c$\n(12 rows)", ha="center", va="center", fontsize=7.5, color=GOLD, fontweight="bold")
    ax1.text(-0.92, 4.5, "mid $b$\n(any len)", ha="center", va="center", fontsize=7.5, color=TEAL, fontweight="bold")
    ax1.text(-0.92, 1.0, "cap $a$\n(12 rows)", ha="center", va="center", fontsize=7.5, color=GOLD, fontweight="bold")
    ax1.text(8.98, 4.5, "4 masks:\n255, 254,\n127, 126", ha="center", va="center", fontsize=7.5, color=SLATE)

    # Panel (b): 4 concrete non-skew examples (H1, H2, H5, H6)
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_xlim(0, 12.2)
    ax2.set_ylim(0, 6.2)
    ax2.axis("off")
    ax2.set_title("(b) Hand-verified non-skew examples (H1, H2, H5, H6)", fontsize=8.8, fontweight="bold", color=NAVY, pad=4)

    def draw_grid_example(ox, oy, scale, cells, tiles, title, subtitle, stranded=None):
        max_r = max(r for r, _ in cells)
        ax2.text(ox + 1.85 * scale, oy + (max_r + 1.65) * scale, title, ha="center", va="center",
                 fontsize=8.0, fontweight="bold", color=NAVY)
        ax2.text(ox + 1.85 * scale, oy - 0.58 * scale, subtitle, ha="center", va="center",
                 fontsize=7.4, color=SLATE)
        palette = ["#99F6E4", "#FDE68A", "#BFDBFE", "#FBCFE8"]
        cell_col = {}
        for idx, t in enumerate(tiles):
            for rc in t:
                cell_col[rc] = palette[idx % len(palette)]
        for r, c in cells:
            y = oy + (max_r - r) * scale
            x = ox + c * scale
            fc = cell_col.get((r, c), "#F8FAFC")
            if stranded and (r, c) in stranded:
                fc = LIGHT_CORAL
            ax2.add_patch(Rectangle((x, y), scale, scale, facecolor=fc, edgecolor="#334155", lw=0.85))
            if stranded and (r, c) in stranded:
                ax2.text(x + scale / 2, y + scale / 2, "X", ha="center", va="center",
                         fontsize=8.0, fontweight="bold", color=CORAL)
        for t in tiles:
            tset = set(t)
            for r, c in t:
                y = oy + (max_r - r) * scale
                x = ox + c * scale
                if (r - 1, c) not in tset:
                    ax2.plot([x, x + scale], [y + scale, y + scale], color=NAVY, lw=1.8)
                if (r + 1, c) not in tset:
                    ax2.plot([x, x + scale], [y, y], color=NAVY, lw=1.8)
                if (r, c - 1) not in tset:
                    ax2.plot([x, x], [y, y + scale], color=NAVY, lw=1.8)
                if (r, c + 1) not in tset:
                    ax2.plot([x + scale, x + scale], [y, y + scale], color=NAVY, lw=1.8)

    h1_cells = [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)]
    h1_tiles = [[(0, 1), (0, 2), (1, 2)], [(1, 0), (1, 1), (2, 1)]]
    draw_grid_example(0.5, 3.62, 0.56, h1_cells, h1_tiles, "H1 (area 6): Tileable", "2 L-trominoes (non-skew)")

    h2_cells = [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3)]
    h2_tiles = [[(1, 0), (1, 1), (2, 1)], [(0, 1), (0, 2), (1, 2)], [(1, 3), (2, 3), (2, 2)]]
    draw_grid_example(6.4, 3.62, 0.56, h2_cells, h2_tiles, "H2 (area 9): Tileable", "3 L-trominoes (non-skew)")

    h5_cells = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 2)]
    h5_forced = [[(1, 3), (1, 2), (2, 2)]]
    draw_grid_example(0.5, 0.45, 0.47, h5_cells, h5_forced, "H5 (area 9): Untileable", "Forced T1 strands (3,2)", stranded={(3, 2)})

    h6_cells = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (3, 4), (4, 3)]
    h6_forced = [[(0, 0), (0, 1), (1, 0)], [(1, 1), (2, 1), (2, 2)]]
    draw_grid_example(6.4, 0.45, 0.42, h6_cells, h6_forced, "H6 (area 12): Untileable", "Forced T1, T2 strand (3,1)", stranded={(3, 1)})

    out = FIG_DIR / "collar_surgery_and_examples.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print("Wrote", out)


def make_closure_and_5x5():
    """Closure saturation + exhaustive 5x5 distribution (Figure 3, reduced in print; no label collisions)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.2, 3.0), dpi=300)
    fig.subplots_adjust(left=0.075, right=0.98, top=0.87, bottom=0.19, wspace=0.44)

    # Panel (a): Seam closure progression across middle lengths 0..11
    ax1.bar(LENGTHS, NEW_PAIRS, color=TEAL, alpha=0.82, edgecolor=NAVY, lw=0.7)
    ax1b = ax1.twinx()
    ax1b.plot(LENGTHS, CUM_PAIRS, "-o", color=CORAL, lw=1.8, ms=3.8)
    for l, n in zip(LENGTHS, NEW_PAIRS):
        if l == 10:
            # Place 238 inside top of bar in crisp white so it never touches cumulative marker!
            ax1.text(l, n - 14, str(n), ha="center", va="top", fontsize=7.5, color="white", fontweight="bold")
        else:
            ax1.text(l, n + 7, str(n), ha="center", va="bottom", fontsize=7.5, color=NAVY, fontweight="bold")
    ax1.set_title("(a) 8-column seam closure saturation", fontsize=8.8, fontweight="bold", color=NAVY, pad=6)
    ax1.set_xlabel("Middle word length $|b|$", fontsize=8.2)
    ax1.set_ylabel("New reachable pairs", fontsize=8.0, color=TEAL)
    ax1b.set_ylabel("Cumulative", fontsize=8.0, color=CORAL, labelpad=3)
    ax1.set_xticks(LENGTHS)
    ax1.set_ylim(0, 290)
    ax1b.set_ylim(0, 2050)
    ax1.tick_params(labelsize=7.8)
    ax1b.tick_params(labelsize=7.8, colors=CORAL)
    ax1.grid(axis="y", alpha=0.25)

    # Panel (b): nonempty translation classes of orthogonally convex regions
    # fitting in the 5 x 5 box, areas divisible by 3 (compute.py a5_* values).
    areas = sorted(int(k.split("_")[1]) for k in VALS
                   if k.startswith("a5_") and k.endswith("_tot")
                   and int(k.split("_")[1]) % 3 == 0)
    tot_mod3 = [val(f"a5_{a}_tot") for a in areas]
    tileable = [val(f"a5_{a}_tile") for a in areas]
    nonskew_tile = [val(f"a5_{a}_nstile") for a in areas]
    assert sum(tileable) == val("n_5x5_tile")
    assert sum(nonskew_tile) == val("n_5x5_ns_tile")

    x = np.arange(len(areas))
    w = 0.27
    ax2.bar(x - w, tot_mod3, width=w, color=LIGHT_NAVY, edgecolor=NAVY, lw=0.7, label=f"All $3 \\mid n$ ({sum(tot_mod3):,} of {val('n_5x5'):,})")
    ax2.bar(x, tileable, width=w, color=TEAL, edgecolor=NAVY, lw=0.6, label=f"Tileable ({val('n_5x5_tile'):,})")
    ax2.bar(x + w, nonskew_tile, width=w, color=GOLD, alpha=0.85, edgecolor=NAVY, lw=0.6, label=f"Tileable non-skew ({val('n_5x5_ns_tile'):,})")
    ax2.set_title("(b) Nonempty translation classes ($5 \\times 5$ box)", fontsize=8.8, fontweight="bold", color=NAVY, pad=6)
    ax2.set_xlabel("Region area $n$ ($3 \\mid n$ shown; $3 \\nmid n$ untileable)", fontsize=8.2)
    ax2.set_ylabel("Translation classes", fontsize=8.0)
    ax2.set_xticks(x)
    ax2.set_xticklabels([str(a) for a in areas], fontsize=7.8)
    ax2.tick_params(labelsize=7.8)
    ax2.legend(fontsize=7.3, frameon=True, loc="upper right")
    ax2.grid(axis="y", alpha=0.25)

    out = FIG_DIR / "closure_and_exhaust_5x5.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print("Wrote", out)


MAKERS = {
    "hero": make_hero,
    "architecture": make_architecture,
    "collar": make_collar_and_examples,
    "closure": make_closure_and_5x5,
}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("-o", "--only", choices=sorted(MAKERS),
                        action="append",
                        help="regenerate only these figures (repeatable)")
    args = parser.parse_args()
    for name in args.only or MAKERS:
        MAKERS[name]()
