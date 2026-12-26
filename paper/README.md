# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation and finite-cube verification script. | Sections 2, 6, 9 | 1 s |
| `paper/figures/make_crossover_and_regret.py` | Generate quantitative two-panel figure: exact SMSE regret vs alpha & Maj_3 excess. | not named in the text | 3 s |
| `paper/figures/make_hero.py` | Generate Page-1 panoramic hero banner (3.7:1) for sequential quadratic prediction. | not named in the text | 1 s |
| `paper/figures/make_proof_architecture.py` | Generate clean planar, zero-crossing Lean dependency DAG of C01-C10. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-18-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `94e07b64596bed492903e05df6cf85a7797ac422631f520a9c066e9f156a8fce`; of this copy: `3543bea3c54fff7a9d5cc5c21e441d7adcfc029386af0fb402601b7936a88bf7`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
