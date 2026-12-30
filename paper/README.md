# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificate.py` | The finite check behind the bound for bundles, and helper computations. | Section 6 | used by `compute.py` |
| `paper/compute.py` | Constants of the paper, the finite check, and numerical tests. | Sections 10, 12 | 16 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/recheck.py` | A second, separate check of the finite table. | Section 6 | not run for this page |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| The table satisfies \|Q - Q'\| <= 2P in the 36 triples (x,6,z), and for each of the 46655 windows s other than (1,1,1,1,1,1) the cost plus the change of the potential, cost(s) + phi(s_0,...,s_4) - phi(s_1,...,s_5), is at most -1/200, where phi is the potential of the table. | The full claim relies on a certificate. Checked by certificate.py in integer arithmetic with outward rounding. Lean proves its own version of this check with another table. | `paper/compute.py`<br>`paper/certificate.py`<br>`paper/recheck.py`, not run for this page; `recheck.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `certificate.out`, `recheck.out`.
The Python import scan found no third-party imports.


These files belong to the edition 2026-12-28-v3 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `1418d999189263211c9b083eadaf9e6c11c3bed8ee24022968156b24f3daa661`; of this copy: `a17cd895a429df538cca758459b186e5a6654f32e71a4dac5e12ad36f70b236f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
