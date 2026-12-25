# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/figures/make_figures.py` | Generate the 4 publication-grade 300-DPI figures for l-tromino-orthoconvex-polytime-decider at near-1:1 print scale. | Section 7 | 17 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

## Files that the paper promises

"The archived search log (searchlog.md, included in the companion verification archive)"

- `searchlog.md`: a copy; the use of our search accounts and the names of our working sessions are taken out; the record files that it names are not here; our short mark for a text that was not read is written out in words. SHA-256 of the original: `aa4c5c927314aa8d974daa7035e9359b1e02fc29bb63e0351740b1a322b40734`; of this copy: `24b1b0cc934c1d4cd755c330c1dd858f8a4f6da145c3869220fe12bf9148099e`.

The numbers in `numbers.json` were written by the Python program "compute" that the paper names. It is not here, because this edition of the paper prints 120 sanity tests, and the public Lean package has 117: the paper also counted three helper lemmas (`rowConvex_of_check`, `colConvex_of_check`, `edgeConnected_of_center`). With the public files the program prints 117, and all its other numbers are the recorded ones. The main theorem does not depend on this count or on the program.

These files belong to the edition 2026-12-11-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `e3cff46f304e31e55ef3a52738384c696d88b91d2defb2880045f53a30d8fe3a`; of this copy: `39033ef79c6e758905ac1eaa935810afa2ab2383119858a3f073472ae70d941b`.
