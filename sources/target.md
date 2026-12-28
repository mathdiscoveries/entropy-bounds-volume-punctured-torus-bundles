# Target statement

## Context

The question is self-posed. Part (A) and its use for 3-braids concern a conjecture of E. Kin, S. Kojima and M. Takasawa, "Entropy vs volume for pseudo-Anosov maps" (arXiv:0812.2941). There I(Sigma) is the infimum of ent(phi)/vol(phi) over the pseudo-Anosov mapping classes phi of a surface Sigma, where vol(phi) is the volume of the mapping torus; Sigma_{1,1} is the once-punctured torus and D_3 the disc with three punctures. The printed text (Conjecture 5.4 in the arXiv version) is:

> "In the case of Σ_{1,1} and D_3, we propose the following conjectures:
> Conjecture 5.4. I(Σ_{1,1}) = ent(LR)/vol(LR) ≈ 0.4741 and I(D_3) = ent(σ_1σ_2^{-1})/vol(σ_1σ_2^{-1}) ≈ 0.2370."

The first equality is the inequality of (A) below: 0.4741... = 1/c0.

## Statement

All logarithms are natural, arcsinh and arccosh are the inverse hyperbolic functions (arccosh with values >= 0), and pi is the usual constant. A 3-manifold is called hyperbolic if it carries a complete hyperbolic metric of finite volume. This metric is unique up to isometry, and vol denotes its volume. A link K in the 3-sphere S^3, with one or more components, is hyperbolic if S^3 - K is hyperbolic, and then vol(K) = vol(S^3 - K). The regular ideal tetrahedron is the ideal tetrahedron in hyperbolic 3-space with all dihedral angles pi/3. Its volume is v_tet = -3 * integral from 0 to pi/3 of log(2 sin t) dt.

SL(2,Z) is the group of 2 x 2 integer matrices of determinant 1, and GL(2,Z) allows determinant 1 or -1. The once-punctured torus is T = (R^2 - Z^2)/Z^2, on which these matrices act linearly. For A in SL(2,Z) the mapping torus M_A is T x [0,1] with (x,1) glued to (A(x),0); it fibres over the circle with fibre T and monodromy A. Using the inverse gluing gives a homeomorphic manifold. If |trace A| >= 3, then A has two distinct real eigenvalues, M_A and M_{-A} are hyperbolic, and log lambda(A), with lambda(A) > 1 the larger absolute value of an eigenvalue, is the entropy of the monodromy. The figure-eight knot complement is the mapping torus of LR. A cyclic cover of it fibred over the circle means a finite cyclic cover obtained by unwrapping the circle direction, with the lifted fibration, that is, the mapping torus of a positive power of LR.

For n >= 2 the braid group on n strands has the standard generators s1, ..., s(n-1), where si is the half twist exchanging strands i and i+1, all half twists turning in the same direction. An n-braid is an element of this group. Its closure is the link in S^3 obtained by joining the top and bottom ends of the strands in the standard way; conjugate braids have the same closure. A closed n-braid is the closure of an n-braid. For three strands D = (s1 s2)^3 is the full twist, which generates the centre. In the displayed normal form m is any integer, k >= 1 is an integer and the exponents a_1, ..., a_{2k} are integers. A link is alternating if it has a diagram in which over- and under-crossings alternate along every component. Reversing the direction of all half twists replaces every closure by its mirror image and changes neither volume nor determinant.

For a link K, Delta_K(t) is its one-variable Alexander polynomial, defined up to multiplication by plus or minus a power of t, and det(K) = |Delta_K(-1)| is its determinant, a nonnegative integer. For n >= 1, W_n is the closure of the 3-braid (s1 s2^{-1})^n.

In (C), "best possible" means that c0 cannot be replaced by any smaller constant in the first inequality of (B) for all hyperbolic closed 3-braids, and the limit is taken as n tends to infinity. In (D), "no such bound" means that there is no real-valued function f on the nonnegative integers with vol(K) <= f(det K) for every hyperbolic closed 5-braid K. The two quantities compared throughout are the volume of a mapping torus divided by the entropy of its monodromy, and the volume of a link divided by the logarithmic function of its determinant on the right-hand side.

Let v_tet = 1.01494... be the volume of the regular ideal tetrahedron, let g = (1+sqrt 5)/2, and put c0 = v_tet/log g = 2.10914 (rounded to five decimal places).

(A) Let A in SL(2,Z) have |trace A| >= 3, let lambda(A) > 1 be the larger absolute value of an eigenvalue, and let M_A be the mapping torus of the once-punctured torus with monodromy A. Then vol(M_A) <= c0 * log lambda(A). Equality holds if and only if A is conjugate in GL(2,Z) to plus or minus a positive power of LR, where L = [[1,0],[1,1]] and R = [[1,1],[0,1]]. That is, equality holds exactly when M_A or its companion with monodromy -A is a cyclic cover of the figure-eight knot complement fibred over the circle.

(B) Let K be a hyperbolic link in S^3 that is the closure of a 3-braid, alternating or not. Then vol(K) < 4 c0 * arcsinh( sqrt(det K) / 2 ). If the braid is conjugate to D^m * s1^{a_1} s2^{-a_2} ... s1^{a_{2k-1}} s2^{-a_{2k}} with D = (s1 s2)^3, all a_i >= 1 and m odd, then the stronger bound vol(K) < 4 c0 * arccosh( sqrt(det K) / 2 ) < 2 c0 * log det(K) holds.

(C) The constant is best possible in (B). For the closures W_n of (s1 s2^{-1})^n with W_n hyperbolic, vol(W_n)/log det(W_n) tends to 2 c0 = 4.2182..., which is less than 2 pi.

(D) No such bound holds for 5-braids. There are hyperbolic closed 5-braids K_N with det(K_N) = 0 for every N and vol(K_N) tending to infinity.
