# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computations for 'A polynomial-time decider and tiling constructor for L-tromino tilings of defect-free orthogonally convex regions'. | Sections 1, 2, 4, 7 | 70 s |
| `paper/figures/make_figures.py` | Generate the 4 publication-grade 300-DPI figures for l-tromino-orthoconvex-polytime-decider at near-1:1 print scale. | Section 7 | 14 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `data/lean-receipt.json`, of which the copy here differs, see Checksums
- `compute.py` reads `data/mutant-receipt-D2C.json`, not in this folder

## Files that the paper promises

"The archived search log (searchlog.md, included in the companion verification archive) targeted a neighbouring straight-Young-diagram claim."

- `searchlog.md`: a copy; the use of our search accounts and the names of our working sessions are taken out; the record files that it names are not here; our short mark for a text that was not read is written out in words. SHA-256 of the original: `aa4c5c927314aa8d974daa7035e9359b1e02fc29bb63e0351740b1a322b40734`; of this copy: `24b1b0cc934c1d4cd755c330c1dd858f8a4f6da145c3869220fe12bf9148099e`.

These files belong to the edition 2026-12-28-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `data/lean-receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `5413dc660c62f8f222464d4d71f017dcf9fec91d0caa3f92787a4e17905b2e60`; of this copy: `29a8ea3c44742f7869ada52cb17ab8e43b123d98834df2e99b131c355484ac73`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `0076cf3bd47826dd27aac19fe2a1f8f8ada75d6e17158cb5203dfcaf98657f0b`; of this copy: `8f4259b697014635589875376c56bfe4d0a978a4bf671a03c76e456af894fdc6`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `9c11dc8c34ebce011bab302283f22021327f2373e1dc4b06d7c96ad826840260`; of this copy: `47d3f75036d576e43f06ba2843cd0896a17acd9b13081ddf909cec9cf3de68de`.
