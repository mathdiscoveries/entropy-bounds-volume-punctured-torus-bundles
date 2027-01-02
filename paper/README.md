# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificate.py` | The finite check behind the bound for bundles, and helper computations. | Sections 6, 12 | used by `compute.py` |
| `paper/compute.py` | Constants of the paper, the finite check, and numerical tests. | Sections 10, 12 | 4 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/recheck.py` | A second, separate check of the finite table. | Section 6 | not run for this page |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| For A in SL(2,Z) with \|tr A\| >= 3, M_A and M_{-A} are hyperbolic and vol(M_A) <= c0 log lambda(A). Equality holds exactly if A is conjugate in GL(2,Z) to plus or minus (LR)^k with k >= 1, equivalently if M_A or M_{-A} is homeomorphic to M_{(LR)^k}, with or without preserving the fibres. | Lean proof assuming five known theorems on hyperbolic bundles Five published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, Milnor on the volume of an ideal tetrahedron, Guéritaud on the layered triangulation and on hyperbolicity, and Futer on the volume by syllables. The matrix A is any element of SL(2,Z) with \|tr A\| >= 3. | none named |
| If A in SL(2,Z) with \|tr A\| >= 3 is not conjugate in GL(2,Z) to plus or minus (LR)^k with k >= 1, then vol(M_A) <= c0 log lambda(A) - 1/100. | Lean proof assuming five known theorems on hyperbolic bundles Five published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, Milnor on the volume of an ideal tetrahedron, Guéritaud on the layered triangulation and on hyperbolicity, and Futer on the volume by syllables. The matrix A satisfies \|tr A\| >= 3 and is not conjugate in GL(2,Z) to plus or minus a positive power of LR. | none named |
| The quotient log lambda(A)/vol(M_A) over all A in SL(2,Z) with \|tr A\| >= 3 has a least value. It is attained at LR and equals 1/c0. | Lean proof assuming five known theorems on hyperbolic bundles Five published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, Milnor on the volume of an ideal tetrahedron, Guéritaud on the layered triangulation and on hyperbolicity, and Futer on the volume by syllables. | none named |
| For a 3-braid w let psi(w) be the product with L^{-1} for sigma_1 and R for sigma_2, and let M_w be the complement of the closure of w and its axis. The quotient log lambda(psi(w))/vol(M_w) over all w with M_w hyperbolic has a least value. It is attained at sigma_1 sigma_2^{-1} and equals 1/(2 c0). | Lean proof assuming seven known theorems on bundles and closed braids Seven published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, Milnor on the volume of an ideal tetrahedron, Guéritaud on the layered triangulation and on hyperbolicity, Futer on the volume by syllables, Futer, Kalfagianni and Purcell on the complement of a closed 3-braid and its axis, and Farb and Margalit on mapping classes of the four-punctured sphere. Lean uses the conjugate matrix with R for sigma_1 and L^{-1} for sigma_2. That log lambda is the entropy of a pseudo-Anosov class is shown only in the text. | none named |
| A hyperbolic closed 3-braid K has vol(K) < 4 c0 arcsinh(sqrt(det K)/2). For a braid conjugate to C^m sigma_1^{a_1} sigma_2^{-a_2} ... with m odd and all a_i >= 1, vol(K) < 4 c0 arccosh(sqrt(det K)/2) < 2 c0 log det K. | Lean proof assuming ten known theorems on bundles and closed braids Ten published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, Milnor on the volume of an ideal tetrahedron, Guéritaud on the layered triangulation and on hyperbolicity, Futer on the volume by syllables, Futer, Kalfagianni and Purcell on the complement of a closed 3-braid and its axis, on hyperbolic closed 3-braids and on their volumes, Thurston on volume under Dehn filling, and Farb and Margalit on mapping classes of the four-punctured sphere. The link is any hyperbolic closure of a 3-braid. | none named |
| A hyperbolic closed 3-braid K with det K >= 3 has vol(K) < 2 pi log det K. | Lean proof assuming nine known theorems on bundles and closed braids Nine published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, Milnor on the volume of an ideal tetrahedron, Guéritaud on the layered triangulation and on hyperbolicity, Futer on the volume by syllables, Futer, Kalfagianni and Purcell on the complement of a closed 3-braid and its axis and on hyperbolic closed 3-braids, Thurston on volume under Dehn filling, and Farb and Margalit on mapping classes of the four-punctured sphere. The link is any hyperbolic closure of a 3-braid with determinant at least 3. | none named |
| If the first bound for closed 3-braids holds with a constant c for all of them, then c >= c0. The weaving links W_n are hyperbolic for all large n, and vol(W_n)/log det W_n tends to 2 c0, which is less than 2 pi. | Lean proof assuming ten known theorems on bundles and closed braids Ten published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, Milnor on the volume of an ideal tetrahedron, Guéritaud on the layered triangulation and on hyperbolicity, Futer on the volume by syllables, Futer, Kalfagianni and Purcell on the complement of a closed 3-braid and its axis, on hyperbolic closed 3-braids and on their volumes, Thurston on volume under Dehn filling, and Farb and Margalit on mapping classes of the four-punctured sphere. | none named |
| There are hyperbolic closed 5-braids K_N with determinant 0 and volume tending to infinity. No real function f satisfies vol(K) <= f(det K) for all hyperbolic closed 5-braids K. | Lean proof assuming ten known theorems on bundles and closed braids Ten published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, Milnor on the volume of an ideal tetrahedron, Guéritaud on the layered triangulation and on hyperbolicity, Futer on the volume by syllables, Futer, Kalfagianni and Purcell on the complement of a closed 3-braid and its axis, on hyperbolic closed 3-braids and on their volumes, Thurston on volume under Dehn filling, and Farb and Margalit on mapping classes of the four-punctured sphere. | none named |
| The table satisfies \|Q - Q'\| <= 2P in the 36 triples (x,6,z), and for each of the 46655 windows s other than (1,1,1,1,1,1) the cost plus the change of the potential, cost(s) + phi(s_0,...,s_4) - phi(s_1,...,s_5), is at most -1/200, where phi is the potential of the table. | The full claim relies on a certificate. Checked by certificate.py in integer arithmetic with outward rounding. Lean proves its own version of this check with another table. | `paper/compute.py`<br>`paper/certificate.py`<br>`paper/recheck.py`, not run for this page; `recheck.out` is what it printed in an earlier run |
| For a, b >= 1 and n >= 2 the closure of (sigma_1^a sigma_2^{-b})^n is hyperbolic with volume greater than 4 n v_tet - 276.6. | Lean proof assuming two known theorems on rigidity and closed braids Two published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, and Futer, Kalfagianni and Purcell on the volumes of hyperbolic closed 3-braids. The exponents satisfy a, b >= 1 and n >= 2. | none named |
| For N >= 2 the complement of K_N is a double cover of that of J_N, K_N is hyperbolic with determinant 0, and vol(K_N) = 2 vol(J_N) > 8 N v_tet - 553.2. | Lean proof assuming two known theorems on rigidity and closed braids Two published theorems taken as hypotheses: Mostow-Prasad rigidity in dimension 3, and Futer, Kalfagianni and Purcell on the volumes of hyperbolic closed 3-braids. The number N is at least 2. | none named |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis The 46655 window inequalities and the 36 conditions on long syllables of Proposition prop:check.
- `paper/certificate.py` checks the hypothesis The 46655 window inequalities and the 36 conditions on long syllables of Proposition prop:check, by the finite check alone.
- `paper/recheck.py`, not run for this page; `recheck.out` is what it printed in an earlier run checks the hypothesis None that the proof needs. It repeats the 46655 window inequalities and the 36 conditions on long syllables of Proposition prop:check with a program that shares no code with certificate.py and does not bound its rounding errors.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
These records are from earlier runs that were not repeated for this page: `certificate.out`, `recheck.out`.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-31-v4 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v6 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `1418d999189263211c9b083eadaf9e6c11c3bed8ee24022968156b24f3daa661`; of this copy: `a17cd895a429df538cca758459b186e5a6654f32e71a4dac5e12ad36f70b236f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
