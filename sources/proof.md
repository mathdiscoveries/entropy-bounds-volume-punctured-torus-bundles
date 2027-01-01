# Entropy bounds the volume of once-punctured torus bundles sharply; determinants of closed 3-braids

The proof of (A) is computer-assisted: it uses one finite certificate (`certificate_table.json`), checked in outward-rounded integer arithmetic by `verify.py` (Proposition 9). Both files are in the same folder as this text. Everything else is an argument covering all cases, resting on published theorems that are named where they are used and listed in Section 15. Floating-point experiments are collected in Section 16; no proof uses them. No human mathematician has yet refereed the proof.

## 0. Statement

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

# Part I. Proof of (A)

## 1. Ideal tetrahedra

Lob(x) = - int_0^x log|2 sin t| dt is continuous, odd and pi-periodic on R, with Lob(0) = Lob(pi) = 0. On (0, pi) it is smooth, Lob'(x) = -log(2 sin x), Lob''(x) = -cot x.

Let Delta be the closed simplex of triples (al, be, ga) with al, be, ga >= 0 and al + be + ga = pi, and V(al, be, ga) = Lob(al) + Lob(be) + Lob(ga).

(Milnor.) Opposite edges of an ideal tetrahedron have equal dihedral angles; the three angles al, be, ga are positive with sum pi, every such triple occurs, and the volume is V(al, be, ga). So v_tet = 3 Lob(pi/3).

**Lemma 1.** V is concave on Delta and strictly concave on its interior.

Proof. In the coordinates al, be the second differential of V is -Q with

    Q = (cot al + cot ga) d al^2 + 2 cot ga d al d be + (cot be + cot ga) d be^2.

Its determinant is cot al cot be + cot be cot ga + cot ga cot al, which is 1 when al + be + ga = pi, and cot al + cot ga = sin be/(sin al sin ga) > 0. So Q is positive definite at interior points. Concavity on Delta follows by continuity. QED

## 2. The function F

For A, B, C > 0 let

    G(al, be, ga) = V(al, be, ga) + al log A + be log B + ga log C on Delta,    F(A, B, C) = max over Delta of G.

G is continuous and concave on Delta and strictly concave on the interior. F is symmetric in its arguments.

**Lemma 2.** Let A_1, A_2, A_3 > 0.

(F0) F is nondecreasing in each argument, and F(kA_1, kA_2, kA_3) = F(A_1, A_2, A_3) + pi log k for k > 0.

(F1) If each A_i is less than the sum of the other two, G has exactly one maximiser on Delta: the angles of the Euclidean triangle with sides A_1, A_2, A_3 (th_k opposite A_k).

(F2) If A_1 >= A_2 + A_3 then F(A_1, A_2, A_3) = pi log A_1.

(F3) For all th_1, th_2, th_3 > 0 with sum pi,

    F(A_1, A_2, A_3) <= sum_k Lob(th_k) + sum_k th_k log(2 sin th_k) + pi max_k ( log A_k - log(2 sin th_k) ).

Proof. (F0) The angles are nonnegative and have sum pi.

(F3) Put c_k = log A_k - log(2 sin th_k), the derivative of Lob(x) + x log A_k at x = th_k. For x in Delta the function h(s) = G(th + s(x - th)) is concave and continuous on [0,1] and differentiable at 0, so

    G(x) = h(1) <= h(0) + h'(0) = sum_k Lob(th_k) + sum_k th_k log A_k + sum_k c_k (x_k - th_k)
         = sum_k Lob(th_k) + sum_k th_k log(2 sin th_k) + sum_k c_k x_k,                         (2.1)

and sum_k c_k x_k <= pi max_k c_k since x_k >= 0 and sum_k x_k = pi.

(F1) Let r be the circumradius of the triangle, so A_k = 2 r sin th_k and c_k = log r for every k. The first line of (2.1) reads G(x) <= G(th) + (log r)(sum x_k - sum th_k) = G(th). So th is a maximiser. If x were another one, G would be constant on the segment from th to x, but near th this segment lies in the interior, where G is strictly concave.

(F2) By (F0) we may take A_1 = 1, so A_2 + A_3 <= 1, and must show F = 0. G(pi, 0, 0) = 0 gives F >= 0. For 0 < eps < 1 let b = (1 + eps) A_2/(A_2 + A_3) and c = (1 + eps) A_3/(A_2 + A_3). Then b + c = 1 + eps > 1 and |b - c| < 1 for small eps (as |b - c| tends to |A_2 - A_3|/(A_2 + A_3) < 1), so there is a triangle with sides 1, b, c. Let th be its angles and r its circumradius: 2 sin th_1 = 1/r, 2 sin th_2 = b/r, 2 sin th_3 = c/r. Since b >= A_2 and c >= A_3, all three numbers log A_k - log(2 sin th_k) are at most log r, and (F3) gives

    F(1, A_2, A_3) <= sum_k Lob(th_k) + th_2 log b + th_3 log c.

As eps -> 0, b + c -> 1 with b and c bounded away from 0, so th -> (pi, 0, 0) and the right side tends to 0. QED

Note that (F2) covers the flat triangles A_1 = A_2 + A_3, and that the maximiser is then the corner (pi, 0, 0), where the tetrahedron has volume 0.

## 3. Edge weights bound the volume

**Lemma 3.** Let M be a hyperbolic 3-manifold with a topological ideal triangulation. Suppose every tetrahedron t carries nonnegative angles with sum pi on its three pairs of opposite edges such that (i) the angles around every edge of M sum to 2 pi and (ii) the sum of V over the tetrahedra is vol(M). Let l_e > 0 be any weights on the edges e of M, and for a tetrahedron t let A_t, B_t, C_t be the products of the weights of the two edges in its three pairs of opposite edges (edges of t are named by their images in M, so an edge of M may occur several times in t). Then

    vol(M) <= D(l) := sum_t F(A_t, B_t, C_t) - 2 pi sum_e log l_e.

Proof. By (i), sum_e log l_e ( (angle sum around e) - 2 pi ) = 0. The sum over e of log l_e times the angle sum around e is a sum over all pairs (t, edge of t); since opposite edges carry equal angles, the part belonging to t is al_t log A_t + be_t log B_t + ga_t log C_t. Adding the zero quantity to (ii) gives vol(M) = sum_t G_t(al_t, be_t, ga_t) - 2 pi sum_e log l_e, and G_t <= F(A_t, B_t, C_t). QED

## 4. The layered triangulation

**Theorem G** (F. Guéritaud, with an appendix by D. Futer, Geom. Topol. 10 (2006) 1239-1284, arXiv:math/0406242). Let phi in SL(2,Z) have two distinct positive eigenvalues and let V_phi be the punctured torus bundle with monodromy phi.

(G1) (Proposition 2.1.) phi is conjugate in SL(2,Z) to a product R^{a_1} L^{b_1} ... R^{a_n} L^{b_n} with n >= 1 and all exponents positive, unique up to cyclic permutation of the pairs. The cyclic word is the sequence of right and left turns made by the axis of phi in the Farey triangles it crosses, over one period.

(G2) (Sections 3, 4.) Let ..., t_0, t_1, ... be the Farey triangles crossed by the axis and e_i the edge between t_{i-1} and t_i. The vertices of a Farey triangle are the slopes of the three edges of an ideal triangulation of T, and passing from t_{i-1} to t_i is a diagonal exchange, realised by an ideal tetrahedron Delta_i. The stack of all Delta_i is homeomorphic to T x R, phi shifts it by the length m of the word, and the quotient V_phi is triangulated by m ideal tetrahedra. The edges of the stack correspond to the vertices of the triangles t_i.

(G3) (Proof of Theorem 1.1.) There are positive phi-invariant angles on the Delta_i, equal on opposite edges, with sum pi in each tetrahedron and sum 2 pi around each edge, for which the ideal hyperbolic tetrahedra with these angles glue to a complete hyperbolic metric of finite volume on V_phi.

(G4) (Theorem 1.1.) If phi in SL(2,Z) has two distinct real eigenvalues, then V_phi is hyperbolic.

By (G3) and Milnor's formula the hypotheses of Lemma 3 hold for this triangulation of V_phi. The mapping torus M_A is V_A or V_{A^{-1}}, according to the gluing convention; these are homeomorphic, and lambda(A) = lambda(A^{-1}). Inverting, rotating, or exchanging L and R replaces the cyclic sequence of syllable lengths by a rotation or a reversal of itself. What follows holds for every cyclic sequence, so conventions do not matter.

**Bookkeeping.** The triangle t_i is entered through e_i and left through e_{i+1}; the common vertex of these edges is the *pivot* of t_i. Consecutive triangles have the same pivot exactly when the axis turns the same way in both. So the maximal runs of triangles with a common pivot are the syllables of the word. Number the syllables cyclically; let a_1, ..., a_n be their lengths (now n is the number of syllables, so n is even and n >= 2), extended n-periodically; let p_i be the pivot of the i-th syllable and t_{i,1}, ..., t_{i,a_i} its triangles in order.

If consecutive triangles have different pivots, both pivots lie on their common edge. So the edge between t_{i,a_i} and t_{i+1,1} is (p_i, p_{i+1}). Inside the fan of p_i write t_{i,j} = (p_i, q_{i,j-1}, q_{i,j}), where (p_i, q_{i,j}) is the edge between t_{i,j} and t_{i,j+1} for 0 < j < a_i; then q_{i,0} = p_{i-1} and q_{i,a_i} = p_{i+1}.

**Lemma 4.** (a) Over one period the tetrahedra are X_{i,j} (exchange across (p_i, q_{i,j})) for 0 < j < a_i, and H_i (exchange across (p_i, p_{i+1})).

(b) The edges of V_phi are, one each, the p_i and the q_{i,j} with 0 < j < a_i, for i modulo n.

(c) The pairs of opposite edges are

    X_{i,j}:  (p_i, p_i),  (q_{i,j}, q_{i,j}),  (q_{i,j-1}, q_{i,j+1});
    H_i:      (p_i, p_i),  (p_{i+1}, p_{i+1}),  (q_{i,a_i-1}, q_{i+1,1}).

Hence for positive n-periodic numbers P_i, and Q_{i,j} (0 < j < a_i), with Q_{i,0} = P_{i-1} and Q_{i,a_i} = P_{i+1}, Lemma 3 gives vol(V_phi) <= D with

    D = sum_{i mod n} [ sum_{j=1}^{a_i - 1} F( P_i^2, Q_{i,j}^2, Q_{i,j-1} Q_{i,j+1} )
                        + F( P_i^2, P_{i+1}^2, Q_{i,a_i-1} Q_{i+1,1} )
                        - 2 pi ( log P_i + sum_{j=1}^{a_i - 1} log Q_{i,j} ) ].          (4.1)

Proof. (a) There is one tetrahedron for each Farey edge crossed. (b) The vertices of the t_{i,j} are the p_i and the q_{i,j}, 0 < j < a_i; phi shifts i by n. (c) Consider the exchange across the Farey edge (s_1, s_2) from the triangle (s_1, s_2, s_3) to (s_1, s_2, s_3'). The two triangles of the first triangulation form a quadrilateral v_1 v_2 v_3 v_4 in which v_1v_2 and v_3v_4 have slope s_1, v_2v_3 and v_4v_1 have slope s_2, v_1v_3 has slope s_3, and the other diagonal v_2v_4 has slope s_3'. The tetrahedron has vertices v_1, ..., v_4, and its pairs of opposite edges have slopes (s_1, s_1), (s_2, s_2), (s_3, s_3'). Apply this to the edge (p_i, q_{i,j}) between (p_i, q_{i,j-1}, q_{i,j}) and (p_i, q_{i,j}, q_{i,j+1}), and to the edge (p_i, p_{i+1}) between (p_i, q_{i,a_i-1}, p_{i+1}) and (p_{i+1}, p_i, q_{i+1,1}). QED

*Short words.* If n = 2, then p_{i-1} and p_{i+1} are different Farey vertices but the same edge of V_phi. Lemma 3 allows repeated edges, and in (4.1) the weights enter only as n-periodic functions, so (4.1) holds for n = 2 as well, including the word RL.

*Count of incidences.* Take a_i = 1 for all i. The edge p_i occurs twice in H_{i-1}, twice in H_i, once in H_{i-2} (as q_{i-1,1}) and once in H_{i+1} (as q_{i+1,0}), so it has degree 6. In general there are sum_i a_i tetrahedra and as many edges, and (c) lists all 6 sum_i a_i incidences.

## 5. Entropy

Let M(a) = [[a, 1], [1, 0]] and J = [[0, 1], [1, 0]]. Then R^a J = M(a) and J R^b J = L^b, so for n even

    N := M(a_1) M(a_2) ... M(a_n) = R^{a_1} L^{a_2} ... R^{a_{n-1}} L^{a_n},   J N J = L^{a_1} R^{a_2} ... L^{a_{n-1}} R^{a_n}.

So if A is conjugate to a positive word with cyclic syllable sequence (a_1, ..., a_n), then lambda(A) is the larger eigenvalue of N. Let t_i = [a_i; a_{i+1}, a_{i+2}, ...] (periodic continued fraction). Then t_i > 1, t_{i+n} = t_i, t_i = a_i + 1/t_{i+1}.

**Lemma 5.** lambda(A) = t_1 t_2 ... t_n.

Proof. With v_i = (t_i, 1)^T, M(a_i) v_{i+1} = (a_i t_{i+1} + 1, t_{i+1})^T = t_{i+1} v_i. Hence N v_1 = N v_{n+1} = (t_1 ... t_n) v_1. Since det N = 1 and t_1 ... t_n > 1, this is the larger eigenvalue. QED

**Lemma 6.** Let u_i > 0 be n-periodic and

    r_i = ( (u_i a_i + 1) t_{i+1} + u_i ) / ( u_{i+1} t_{i+1} + 1 ).

Then r_1 r_2 ... r_n = lambda(A).

Proof. With the row vector l_i = (u_i, 1), l_i M(a_i) v_{i+1} is the numerator and l_{i+1} v_{i+1} is the denominator. As M(a_i) v_{i+1} = t_{i+1} v_i, r_i = t_{i+1} (l_i v_i)/(l_{i+1} v_{i+1}). The fractions cancel around the cycle and Lemma 5 applies. QED

**Lemma 7.** For up, un > 0 and a >= 1 let m(t) = ((up a + 1) t + up)/(un t + 1), t > 0, and m(infinity) = (up a + 1)/un.

(a) m is monotone; so m(t) >= min(m(lo), m(hi)) for 0 < lo <= t <= hi <= infinity.
(b) For fixed t, m(t) increases with a.
(c) If up = un = g and a = 1 then m(t) = g for all t.

Proof. (a) m is a Möbius function (or a constant) without a pole on (0, infinity). (b) is clear. (c) (g + 1) t + g = g (g t + 1) since g + 1 = g^2. QED

## 6. Long syllables

**Lemma 8.** Let a >= 4 be an integer and P, Q, R > 0 with |Q - R| <= 2P. For 1 <= j <= a - 1 put

    Q_j = min( Q + (j - 1) P,  R + (a - 1 - j) P ).

(a) Q_1 = Q, Q_{a-1} = R and all Q_j > 0.
(b) Q_2 <= Q + P and Q_{a-2} <= R + P.
(c) For 2 <= j <= a - 2: F(P^2, Q_j^2, Q_{j-1} Q_{j+1}) = 2 pi log Q_j.
(d) If these are the weights Q_{i,j} of a syllable with a_i = a, P_i = P, then the part of (4.1) belonging to the fan satisfies

    sum_{j=1}^{a-1} F( P^2, Q_j^2, Q_{j-1} Q_{j+1} ) - 2 pi ( log P + sum_{j=1}^{a-1} log Q_j )
      <= F( P^2, Q^2, P_{i-1}(Q + P) ) + F( P^2, R^2, P_{i+1}(R + P) ) - 2 pi ( log P + log Q + log R ),

where on the left Q_0 = P_{i-1} and Q_a = P_{i+1}.

Proof. (a) R + (a - 2)P >= R + 2P >= Q and Q + (a - 2)P >= Q + 2P >= R. (b) is clear. (c) Suppose Q_j = Q + (j - 1)P. Then 0 < Q_{j-1} <= Q_j - P and Q_{j+1} <= Q_j + P, so Q_{j-1}Q_{j+1} <= Q_j^2 - P^2. If Q_j = R + (a - 1 - j)P the same holds with j - 1 and j + 1 exchanged. So Q_j^2 >= P^2 + Q_{j-1}Q_{j+1}, and (F2) gives F = pi log Q_j^2. (d) By (c) the terms 2 <= j <= a - 2 cancel against their edge terms. For j = 1 and j = a - 1 (different, since a >= 4) use (b) and the monotonicity (F0). QED

The bound in (d) does not depend on a.

## 7. The certificate

### 7.1 Definitions

Let S = {1, ..., 6}; the class of a syllable length a is min(a, 6). The file `certificate_table.json` contains

- for every (x, y, z) in S^3 a triple W(x, y, z) = (P, L, R), where P is a positive rational and L, R are lists of positive rationals (integers over 10^9); L has y - 1 entries and R none if y <= 5, and L, R have one entry each if y = 6; and W(1,1,1) = (1, (), ());
- for every v in S^5 a rational phi(v) (an integer over 10^6).

For a window s = (s_0, ..., s_5) in S^6 let

    Pm = P of W(s_0,s_1,s_2),  (P0, L0, R0) = W(s_1,s_2,s_3),  (P1, L1, R1) = W(s_2,s_3,s_4),  P2 = P of W(s_3,s_4,s_5).

*Fan term T and the number last.* If s_2 = a <= 5, let Q_0 = Pm, (Q_1, ..., Q_{a-1}) = L0, Q_a = P1, T = sum_{j=1}^{a-1} F(P0^2, Q_j^2, Q_{j-1}Q_{j+1}) and last = Q_{a-1} (so T = 0, last = Pm if a = 1). If s_2 = 6, with L0 = (x), R0 = (y), let T = F(P0^2, x^2, Pm(x + P0)) + F(P0^2, y^2, P1(y + P0)) and last = y.

*first* = P2 if s_3 = 1, and the first entry of L1 otherwise.

    H = F(P0^2, P1^2, last * first),
    E = 2 pi ( log P0 + sum of the logs of the entries of L0 and R0 ),
    V(s) = T + H - E.

*Entropy term.* u(x, y) = y + 1/(x + 1/g), up = u(s_0, s_1), un = u(s_1, s_2). Start with [lo, hi] = [1, infinity] and for b = s_5, s_4, s_3 in this order replace it by [ b + 1/hi, b + 1/lo ] if b <= 5 and by [ b + 1/hi, infinity ] if b = 6 (with 1/infinity = 0). With m as in Lemma 7 for a = s_2, let e(s) = min( log m(lo), log m(hi) ).

    cost(s) = V(s) - c0 e(s).

### 7.2 The finite check

**Proposition 9 (computer-assisted).** The table (165803 bytes, SHA-256 `7181b1a33fee14ac97dd15ddff1342b12de83764b6301983481975d3525a1403`) satisfies, with delta = 1/200:

(C1) it has the shape just described;
(C2) |x - y| <= 2P for the entries L = (x), R = (y), P of each of the 36 triples W(., 6, .);
(C3) for each of the 6^6 - 1 = 46655 windows s other than (1,1,1,1,1,1),

    cost(s) + phi(s_0, ..., s_4) - phi(s_1, ..., s_5) <= -delta.

Proof. `verify.py` checks (C1), (C2) in integers (its items T1, T2) and computes for each window a rigorous upper bound of the left side of (C3) (item T3). The largest of the 46655 bounds is -0.005999..., at the window (2,3,2,1,5,2). The Appendix gives the formulas used and proves them. QED

### 7.3 From windows to all words

**Theorem 10.** Let a_1, ..., a_n (n even, n >= 2) be positive integers, extended n-periodically, let A in SL(2,Z) be conjugate in SL(2,Z) to a positive word in L and R with this cyclic syllable sequence, and let s_i = min(a_i, 6). Let N' be the number of i in {1, ..., n} for which the window w_i = (s_{i-2}, s_{i-1}, s_i, s_{i+1}, s_{i+2}, s_{i+3}) is not constant equal to 1. Then

    vol(M_A) <= c0 log lambda(A) - N'/200.

Proof. A positive word containing both letters has trace >= 3 (Lemma 11 below), so Theorem G applies to A.

*Weights.* Let (P_i, L_i, R_i) = W(s_{i-1}, s_i, s_{i+1}). Give p_i the weight P_i. If a_i <= 5, let Q_{i,1}, ..., Q_{i,a_i-1} be the entries of L_i. If a_i >= 6, use the weights of Lemma 8 with a = a_i, P = P_i, L_i = (Q), R_i = (R); the hypothesis |Q - R| <= 2P is (C2). All weights are positive and n-periodic.

*Volume.* By Lemma 4, vol(M_A) <= D. We show that the i-th summand of (4.1) is at most V(w_i). For s = w_i we have Pm = P_{i-1}, P0 = P_i, P1 = P_{i+1}, P2 = P_{i+2}, L0 = L_i, R0 = R_i, L1 = L_{i+1}. If a_i <= 5, the fan and edge terms are exactly T - E. If a_i >= 6 they are at most T - E by Lemma 8(d). In the hinge term, Q_{i,a_i-1} is P_{i-1} if a_i = 1, the last entry of L_i if 2 <= a_i <= 5, and the entry of R_i if a_i >= 6 (Lemma 8(a)); this is "last". And Q_{i+1,1} is P_{i+2} if a_{i+1} = 1 and the first entry of L_{i+1} otherwise (Lemma 8(a) again if a_{i+1} >= 6); this is "first". So the hinge term is H, and

    vol(M_A) <= sum_{i=1}^n V(w_i).

*Entropy.* Let u_i = u(s_{i-2}, s_{i-1}). By Lemma 6, log lambda(A) = sum_i log r_i. For s = w_i, up = u_i and un = u_{i+1}, so r_i is the value at t_{i+1} of the function m of Lemma 7 with a_i in place of a. Now t_{i+4} lies in [1, infinity], and if t_{k+1} lies in [lo, hi] then t_k = a_k + 1/t_{k+1} lies in [a_k + 1/hi, a_k + 1/lo], which is contained in the interval prescribed for b = s_k, because a_k = s_k if s_k <= 5 and a_k >= 6 if s_k = 6. Using k = i+3, i+2, i+1 we get lo <= t_{i+1} <= hi for the final interval. Since a_i >= s_i, Lemma 7(b) and (a) give log r_i >= e(w_i). Therefore log lambda(A) >= sum_i e(w_i).

*The all-ones window.* For s = (1,1,1,1,1,1) all weights are 1, T = 0, E = 0, last = first = 1, so V(s) = F(1,1,1) = 3 Lob(pi/3) = v_tet by (F1). Also u(1,1) = 1 + 1/(1 + 1/g) = 1 + 1/g = g, because 1 + 1/g = g; by Lemma 7(c) e(s) = log g. So cost(s) = v_tet - c0 log g = 0 exactly, and the two values of phi in (C3) are equal.

*Summation.* As c0 > 0, vol(M_A) - c0 log lambda(A) <= sum_{i=1}^n cost(w_i). The last five entries of w_i are the first five entries of w_{i+1}, and w_{i+n} = w_i, so the sum over i = 1, ..., n of phi(first five of w_i) - phi(last five of w_i) is 0. Adding it, the i-th term is 0 for the all-ones window (1,1,1,1,1,1) and at most -1/200 for every other window, by (C3). The other constant windows, such as (2,2,2,2,2,2) for the word R^2 L^2, are among the latter: there the two values of phi cancel and (C3) says cost(s) <= -1/200. So the sum is at most -N'/200. QED

If n < 6 a window wraps around the cyclic word more than once. Only n-periodicity was used, so nothing changes.

**Lemma 11.** Let A = L^{a_1} R^{a_2} ... L^{a_{2k-1}} R^{a_{2k}} with k >= 1 and all a_i >= 1. Then trace A >= 3; so lambda(A) > 1 and trace A = lambda(A) + 1/lambda(A).

Proof. A product [[p,q],[r,s]] of matrices L and R (possibly empty) has q, r >= 0 and p, s >= 1, by induction. Write A = L^a R^b N with a = a_1, b = a_2 and N = [[p,q],[r,s]] such a product. As L^a R^b = [[1,b],[a,ab+1]], trace A = p + br + aq + (ab+1)s >= 1 + 2 = 3. QED

## 8. End of the proof of (A)

Let A in SL(2,Z) with |trace A| >= 3.

**Sign.** By (G4), M_A and M_{-A} are hyperbolic. The matrix -I acts on T and commutes with A, and (-A)^2 = A^2, so M_{A^2} is a double cover of both M_A and M_{-A}. Volume is multiplicative in finite covers (the pulled-back metric is complete, and the metric is unique). Hence vol(M_{-A}) = vol(M_{A^2})/2 = vol(M_A). Also lambda(-A) = lambda(A), because the eigenvalues of -A are the negatives of those of A and lambda is the larger of their absolute values. The condition "conjugate in GL(2,Z) to plus or minus a positive power of LR" is the same for A and -A. So we may assume trace A >= 3; then both eigenvalues are positive.

**Inequality and strictness.** By (G1), A is conjugate in SL(2,Z) to a positive word containing both letters. Theorem 10 gives vol(M_A) <= c0 log lambda(A) - N'/200. If some a_i >= 2, then w_i is not constant equal to 1, so N' >= 1 and the inequality is strict.

**Equality.** Suppose all a_i = 1. Then A is conjugate to (LR)^k with k = n/2 (note RL = L^{-1}(LR)L), t_i = g for all i, and c0 log lambda(A) = c0 log g^{2k} = 2k v_tet. The bundle M_{LR} is the figure-eight knot complement, of volume 2 v_tet, and M_{(LR)^k} is its k-fold cyclic cover, so vol(M_A) = 2k v_tet and equality holds. (Directly: by Section 4 the triangulation has 2k tetrahedra and all edges of degree 6. Make all tetrahedra regular. The shape parameter of a regular ideal tetrahedron at each edge is exp(i pi/3), and the product of six of them is 1 with angle sum 2 pi, so the metrics glue to a hyperbolic metric. The cusp is tiled by triangles that are equilateral with all shape parameters exp(i pi/3), so the derivative of its holonomy is a product of numbers exp(+-i pi/3) and signs, of modulus 1; hence a horospherical cross-section closes up and the metric is complete. The volume is 2k v_tet.)

So for |trace A| >= 3 equality holds if and only if A or -A is conjugate in SL(2,Z) to (LR)^k for some k >= 1.

**GL(2,Z).** If A is conjugate to +-(LR)^k by a matrix BJ with B in SL(2,Z), then, since J(LR)^kJ = (RL)^k = L^{-1}(LR)^kL, A is conjugate to +-(LR)^k in SL(2,Z) too. So conjugacy in GL(2,Z) and in SL(2,Z) give the same condition. This proves the first two assertions of (A).

**The last sentence of (A).** The k-fold cyclic cover of the figure-eight knot complement M_{LR} that unwraps the circle direction is M_{(LR)^k}. If A or -A is conjugate to (LR)^k, then M_A or M_{-A} is this cover. Conversely let M_{A'}, with A' = A or A' = -A, be homeomorphic to M_{(LR)^k} (preserving the fibrations or not). For B in SL(2,Z) with trace B not 2, H_1(M_B) = Z + Z^2/(B - I)Z^2 has torsion of order |det(B - I)| = |2 - trace B|. With tau = trace (LR)^k >= 3 this gives |2 - trace A'| = tau - 2, so trace A' = tau or trace A' = 4 - tau. In the second case |trace A'| >= 3 and 4 - tau <= 1 force |trace A'| = tau - 4 < tau, so lambda(A') < lambda((LR)^k), and the inequality already proved gives

    vol(M_{A'}) <= c0 log lambda(A') < c0 log lambda((LR)^k) = vol(M_{(LR)^k}),

a contradiction. So trace A' = tau, lambda(A') = lambda((LR)^k), and vol(M_{A'}) = vol(M_{(LR)^k}) = c0 log lambda(A'): equality holds for A', hence for A. This completes the proof of (A). QED

# Part II. Proof of (B)

## 9. Braids, bundles and determinants

B_n is the braid group with generators s1, ..., s(n-1). For a braid w with closure K, the *axis* is the unknot around which the closed braid winds, and M_w = S^3 - (K u axis). The complement of the axis is an open solid torus fibred by discs that K meets in n points each; so M_w is the mapping torus of the n-punctured open disc, that is, of the sphere with n + 1 punctures, under the mapping class of w.

[FKP11] denotes D. Futer, E. Kalfagianni, J. Purcell, "Cusp areas of Farey manifolds and applications to knot theory", IMRN 2010, no. 23, 4434-4497, arXiv:0808.2716.

**Theorem S** (Schreier; [FKP11], Theorem 5.1). Every w in B_3 is conjugate to exactly one of: (1) D^m s1^{p_1} s2^{-q_1} ... s1^{p_k} s2^{-q_k} with m in Z, k >= 1 and all p_i, q_i >= 1; (2) D^m s1^p; (3) D^m s1s2; (4) D^m s1s2s1; (5) D^m s1s2s1s2, with m, p in Z. The form is unique up to cyclic permutation of the word after D^m. Braids of form (1) are called *generic*.

**Theorem H** ([FKP11], Theorems 5.2 and 5.5). M_w is hyperbolic if and only if w is generic. The closure of w is hyperbolic if and only if w is generic and not conjugate to s1^p s2^q for any integers p, q.

So the 3-braids excluded in (B) by the word "hyperbolic" are those of forms (2) to (5) and those conjugate to some s1^p s2^q. For (B) only the following direction is needed: a braid with hyperbolic closure is generic. Its reason is short: for forms (2) to (5) the monodromy is reducible with three-punctured-sphere pieces, or periodic, so M_w has Gromov norm 0; Gromov norm does not increase under Dehn filling; and a hyperbolic manifold has positive Gromov norm.

**Theorem V** (W. Thurston, Geometry and Topology of 3-Manifolds, Theorem 6.5.6). If M is hyperbolic of finite volume and N is a hyperbolic manifold obtained by Dehn filling at least one cusp of M, then vol(N) < vol(M).

**Theorem Bu** (Burau; J. Birman, Braids, Links, and Mapping Class Groups, Theorem 3.11). For the reduced Burau representation psi_t of B_n and K the closure of w, det(I - psi_t(w)) = (1 + t + ... + t^{n-1}) Delta_K(t) up to a unit +-t^j.

Let psi = psi_{-1}. On generators psi(s_i) = I - E_{i,i-1} + E_{i,i+1} (terms with index 0 or n omitted). For odd n, 1 + t + ... + t^{n-1} = 1 at t = -1, so

    det(K) = |det(I - psi(w))|    (n odd).                                        (9.1)

For n = 3: psi(s1) = [[1,1],[0,1]] = R and psi(s2) = [[1,0],[-1,1]] = L^{-1}.

**Lemma 12 (volume).** Let w = D^m s1^{a_1} s2^{-a_2} ... s1^{a_{2k-1}} s2^{-a_{2k}} with k >= 1, all a_i >= 1, m in Z, and A = L^{a_1} R^{a_2} ... L^{a_{2k-1}} R^{a_{2k}}. Then M_w is hyperbolic and vol(M_w) = 2 vol(M_A).

Proof. *The monodromy.* Let D_3 be the closed disc with marked points p_1, p_2, p_3 and Sigma -> D_3 the double cover branched at them; Sigma is a torus with one boundary circle. The half twist s_i about the segment [p_i, p_{i+1}] lifts to the Dehn twist about the preimage c_i of this segment (Farb-Margalit, A Primer on Mapping Class Groups, Section 9.4). The curves c_1, c_2 meet once, over p_2, and both twists turn the same way. In a suitable basis of H_1(Sigma) = Z^2 the two twists act by R and L^{-1}, or by R^{-1} and L; the second pair is conjugate to the first by diag(1,-1). So we may choose the basis so that s1 acts by R and s2 by L^{-1}. As (R L^{-1})^3 = -I, w acts by

    B = (-1)^m R^{a_1} L^{a_2} ... R^{a_{2k-1}} L^{a_{2k}} = (-1)^m J A J.

Cap Sigma off to a torus R^2/2Z^2 on which the deck involution is x -> -x; its fixed points Z^2/2Z^2 lie over p_1, p_2, p_3 and the point p_inf that replaces the boundary of D_3, with p_inf below 0. Let S be the quotient sphere without its four branch points. The linear map B induces a homeomorphism of S fixing the puncture p_inf, and so does w; both have the same action, up to sign, on H_1 of the torus. The action on H_1 up to sign is a homomorphism Mod(S) -> PSL(2,Z) whose kernel is a group (Z/2)^2 permuting the four punctures simply transitively (Farb-Margalit, Proposition 2.7). So it is injective on the stabiliser of p_inf, and w is isotopic on S to the map induced by B. Hence M_w is homeomorphic to the mapping torus N_B of S under B. As -I induces the identity on S, N_B = N_{JAJ}.

*The covers.* Put R_4 = (R^2 - Z^2)/2Z^2, a torus with four punctures, and A' = JAJ. The linear map A' induces homeomorphisms of R_4, of T = (R^2 - Z^2)/Z^2 and of S = R_4/(x ~ -x), compatible with the projections R_4 -> T and R_4 -> S. The first is a covering of degree [Z^2 : 2Z^2] = 4. The second is the quotient by an involution whose fixed points satisfy 2x in 2Z^2, that is x in Z^2; these are removed, so it is free and the covering has degree 2. So the mapping torus P of R_4 under A' covers M_{A'} with degree 4 and N_{A'} = M_w with degree 2.

M_{A'} is hyperbolic by (G4), as trace A >= 3 (Lemma 11), so P is hyperbolic. M_w is hyperbolic by Theorem H. Volume is multiplicative in finite covers, so 2 vol(M_w) = vol(P) = 4 vol(M_{A'}), and M_{A'} is homeomorphic to M_A via J. QED

**Lemma 13 (determinant).** With w, A as in Lemma 12 and lambda = lambda(A): det(K) = lambda + 1/lambda - 2 if m is even, and det(K) = lambda + 1/lambda + 2 if m is odd.

Proof. psi(s1 s2) = R L^{-1} = [[0,1],[-1,1]], with cube -I. So psi(D) = -I and psi(w) = (-1)^m R^{a_1} L^{a_2} ... L^{a_{2k}} = (-1)^m JAJ. For a 2 x 2 matrix X of determinant 1, det(I - X) = 2 - trace X. By (9.1), det(K) = |2 - (-1)^m trace A|, and trace A = lambda + 1/lambda >= 3. QED

## 10. End of the proof of (B)

Let K be hyperbolic and the closure of w_0 in B_3. By Theorem H, w_0 is conjugate to a braid w as in Lemma 12; K is the closure of w. Let A and lambda be as there. M_w is hyperbolic of volume 2 vol(M_A), and S^3 - K is obtained from it by filling the cusp of the axis along the meridian of the axis. By Theorem V and part (A),

    vol(K) < vol(M_w) = 2 vol(M_A) <= 2 c0 log lambda.                            (10.1)

The first inequality is strict for every K. Put d = det(K) and x = (1/2) log lambda > 0.

*m even.* d = lambda + 1/lambda - 2 = 4 sinh^2 x, so log lambda = 2 arcsinh(sqrt(d)/2) and (10.1) reads vol(K) < 4 c0 arcsinh(sqrt(d)/2).

*m odd.* d = lambda + 1/lambda + 2 = 4 cosh^2 x, so log lambda = 2 arccosh(sqrt(d)/2) and (10.1) reads vol(K) < 4 c0 arccosh(sqrt(d)/2). Since lambda < d, also 4 c0 arccosh(sqrt(d)/2) = 2 c0 log lambda < 2 c0 log d. Finally arccosh y = log(y + sqrt(y^2 - 1)) < log(y + sqrt(y^2 + 1)) = arcsinh y for y >= 1, so the first bound of (B) holds too.

If the given braid is conjugate to the displayed normal form with m odd, that form is used as w and the second case applies. This proves (B). QED

# Part III. Proof of (C)

## 11. Cyclic covers and long fillings

**Theorem F** (D. Futer, E. Kalfagianni, J. Purcell, "Dehn filling, volume, and the Jones polynomial", J. Differential Geom. 78 (2008) 429-464, arXiv:math/0612138, Theorem 1.1). Let M be a complete hyperbolic manifold of finite volume with cusps, C_1, ..., C_k disjoint horoball neighbourhoods of some of the cusps, and s_i slopes on dC_i, each of length greater than 2 pi; let l_min be the least of these lengths. If M(s_1, ..., s_k) satisfies the geometrization conjecture, then it is hyperbolic and vol(M(s_1, ..., s_k)) >= (1 - (2 pi/l_min)^2)^{3/2} vol(M). (If some cusp is left unfilled, geometrization holds by Thurston's theorem for Haken manifolds.)

**Lemma 14.** Let b in B_n be such that M_b is hyperbolic. There is a number l > 0 such that for every integer q >= 1 with q l > 2 pi the closure of b^q is a hyperbolic link and

    vol(closure of b^q) >= (1 - (2 pi/(q l))^2)^{3/2} q vol(M_b).

Moreover M_{b^q} is hyperbolic of volume q vol(M_b) for every q >= 1.

Proof. Let V = D x S^1 be the solid torus S^3 - (open neighbourhood of the axis), D a closed disc, so that the closed braid is transverse to the discs D x {point}, and S^3 is recovered by filling along the slope mu = {point of dD} x S^1, the meridian of the axis. Unwrapping the S^1-factor q times gives a q-fold cyclic cover V -> V. The preimage of the closure of b is the closure of b^q, and the preimage of mu is one curve mu_q, again of the form {point} x S^1. So M_{b^q} is the q-fold cyclic cover of M_b, and S^3 - (closure of b^q) is M_{b^q} filled along mu_q. In particular M_{b^q} is hyperbolic of volume q vol(M_b).

Let C be a horoball neighbourhood of the axis cusp of M_b and l > 0 the length of mu on the flat torus dC. The preimage C_q of C is connected, because mu maps to a generator of the deck group Z/q, and is a horoball neighbourhood of the axis cusp of M_{b^q}; a closed geodesic in the class mu_q covers a closed geodesic in the class mu exactly q times, so mu_q has length q l. At least one cusp, belonging to the closed braid, stays unfilled. Theorem F with k = 1 gives the claim. QED

## 12. End of the proof of (C)

W_n is the closure of w_n = (s1 s2^{-1})^n, which is of the form in Lemma 12 with m = 0 and A = (LR)^n. LR = [[1,1],[1,2]] has trace 3 and larger eigenvalue g^2, so lambda(A) = g^{2n}. By Lemma 13

    det(W_n) = g^{2n} + g^{-2n} - 2 = (g^n - g^{-n})^2,    log det(W_n) = 2n log g + 2 log(1 - g^{-2n}).

By Lemma 12 and part (A), vol(M_{s1 s2^{-1}}) = 2 vol(M_{LR}) = 4 v_tet.

*Upper bound.* If W_n is hyperbolic, (10.1) gives vol(W_n) < 2 c0 log g^{2n} = 4 n v_tet.

*Lower bound.* By Lemma 14 with b = s1 s2^{-1} there is l > 0 such that for all n > 2 pi/l the link W_n is hyperbolic and vol(W_n) >= (1 - (2 pi/(n l))^2)^{3/2} 4 n v_tet.

So vol(W_n)/(4 n v_tet) -> 1 as n -> infinity, and

    vol(W_n)/log det(W_n) -> 4 v_tet/(2 log g) = 2 c0 = 4.2182... < 6.2831... = 2 pi.

(W_n is hyperbolic for all large n, so the limit is over an infinite set. By Theorem H it is hyperbolic exactly for n >= 2; this is not needed.)

*Best possible.* Suppose vol(K) < 4 c arcsinh(sqrt(det K)/2) held for all hyperbolic closed 3-braids with a constant c < c0. For W_n, arcsinh(sqrt(det W_n)/2) = arcsinh(sinh(n log g)) = n log g, so vol(W_n)/(4 n v_tet) < c/c0 < 1 for all large n, contradicting the limit 1. This proves (C). QED

# Part IV. Proof of (D)

## 13. The braid and its determinant

In B_5 put

    P = (s2 s3)^6,   h = s1 s4,   b = P h P^{-1} h^{-1}.

At t = -1 the reduced Burau matrices are

    psi(s1) = [[1,1,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]],     psi(s2) = [[1,0,0,0],[-1,1,1,0],[0,0,1,0],[0,0,0,1]],
    psi(s3) = [[1,0,0,0],[0,1,0,0],[0,-1,1,1],[0,0,0,1]],    psi(s4) = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,-1,1]].

For Y = psi(s2) psi(s3):

    Y   = [[1,0,0,0],[-1,0,1,1],[0,-1,1,1],[0,0,0,1]],
    Y^2 = [[1,0,0,0],[-1,-1,1,2],[1,-1,0,1],[0,0,0,1]],
    Y^3 = [[1,0,0,0],[0,-1,0,2],[2,0,-1,0],[0,0,0,1]],      Y^6 = I.

(The second row of Y^6 is -(0,-1,0,2) + 2(0,0,0,1) = (0,1,0,0), the third is 2(1,0,0,0) - (2,0,-1,0) = (0,0,1,0).) So psi(P) = I and psi(b) = psi(h) psi(h)^{-1} = I. For every q >= 1, psi(b^q) = I, and (9.1) with n = 5 gives

    det(closure of b^q) = |det(I - I)| = 0.

(`verify.py`, item T6, repeats this computation from the 28-letter word of b.)

## 14. Hyperbolicity and volume

**Theorem T** (W. Thurston, arXiv:math/9801045; J.-P. Otal, Astérisque 235). The mapping torus of a pseudo-Anosov homeomorphism of a surface of finite type with negative Euler characteristic is hyperbolic of finite volume.

**Theorem P** (Thurston's construction; Farb-Margalit, Theorem 14.1; compare R. Penner, Trans. Amer. Math. Soc. 310 (1988) 179-197, Theorem 3.1). Let c, d be simple closed curves in minimal position on an oriented surface F of finite type such that every component of F - (c u d) is a disc with at most one puncture, and let j = i(c, d). There is a homomorphism from the group generated by the Dehn twists T_c, T_d to PSL(2,R) with T_c -> [[1,-j],[0,1]], T_d -> [[1,0],[j,1]], and an element with hyperbolic image is pseudo-Anosov.

**The curves.** Let D_5 be the closed disc with marked points p_1, ..., p_5 in this order on a line; s_i is the half twist exchanging p_i, p_{i+1}. Let c be the boundary of a thin neighbourhood E_c of the segment [p_2, p_4]. The full twist (s2 s3)^3 of the strands 2, 3, 4 is a Dehn twist T_c^{+-1}, so P = T_c^{+-2}. Let d = h(c). As h preserves orientation, h T_c h^{-1} = T_d, so

    b = P (h P^{-1} h^{-1}) = T_c^2 T_d^{-2}   or   T_c^{-2} T_d^2.

(If products in B_5 are read in the other order, d is h^{-1}(c), the mirror image of h(c) in the line; the description below is symmetric under this reflection.)

The curve d bounds a thin neighbourhood E_d of the arc q = h([p_2, p_4]). The half twist s1 turns a disc about [p_1, p_2] by the angle pi, moving the left end of the segment from p_2 to p_1; s4 turns a disc about [p_4, p_5] by pi in the same sense, moving the right end from p_4 to p_5. Following the segment, q starts at p_1, passes p_2 on one side of the line (say above), crosses to the line between p_2 and p_3, runs through p_3, leaves the line between p_3 and p_4 to the other side (below), passes below p_4 and ends at p_5. So q crosses c exactly twice: it enters E_c between p_2 and p_3 from above, and leaves it between p_3 and p_4 below. Since d runs along q twice, once on each side, d crosses c in exactly 4 points.

**The regions.** Replace the boundary of D_5 by a puncture p_inf, so that the surface is a sphere with 6 punctures. The complement of c u d consists of:

- the three pieces into which c cuts E_d: the end piece around p_1 (outside E_c), the middle piece around p_3 (inside E_c), and the end piece around p_5 (outside E_c);
- the two pieces of E_c - E_d: the strip E_d crosses E_c from its upper to its lower side between p_2 and p_4, so one piece contains p_2 and the other p_4;
- the outside of E_c u E_d. The discs E_c, E_d meet in one disc, the middle piece, so their union is a disc and the outside is a disc, containing p_inf.

These are 6 discs, each with exactly one puncture, in agreement with Euler's formula 4 - 8 + 6 = 2. Since no region is an unpunctured disc, c and d are in minimal position by the bigon criterion (Farb-Margalit, Proposition 1.7), and i(c, d) = 4.

**M_b is hyperbolic.** By Theorem P with j = 4, T_c^2 T_d^{-2} has image

    [[1,-8],[0,1]] [[1,0],[-8,1]] = [[65,-8],[-8,1]]

of trace 66 > 2, so it is pseudo-Anosov on the six-punctured sphere. T_c^{-2} T_d^2 has image [[1,8],[0,1]] [[1,0],[8,1]], also of trace 66. So b is pseudo-Anosov, and M_b, the mapping torus of the six-punctured sphere under b, is hyperbolic by Theorem T.

**The links.** Let l > 0 be the number of Lemma 14 for b in B_5 and N_0 the least positive integer with N_0 l > 2 pi. For N >= 1 let K_N be the closure of the 5-braid b^{N_0 - 1 + N}. Since (N_0 - 1 + N) l > 2 pi, Lemma 14 shows that every K_N is hyperbolic and

    vol(K_N) >= (1 - (2 pi/((N_0 - 1 + N) l))^2)^{3/2} (N_0 - 1 + N) vol(M_b) -> infinity.

By Section 13, det(K_N) = 0 for every N. If f were a real-valued function on the nonnegative integers with vol(K) <= f(det K) for every hyperbolic closed 5-braid K, then vol(K_N) <= f(0) for all N, which is false. This proves (D). QED

# Part V. Remarks, sources, tests

**A consequence.** E. Kin, S. Kojima and M. Takasawa ("Entropy vs volume for pseudo-Anosov maps", arXiv:0812.2941) set I(F) = inf ent(phi)/vol(phi) over the pseudo-Anosov classes phi of a surface F and conjectured (Conjecture 5.4)

    I(Sigma_{1,1}) = ent(LR)/vol(LR) = 0.4741...,     I(D_3) = ent(s1 s2^{-1})/vol(s1 s2^{-1}) = 0.2370...,

for the once-punctured torus and the disc with three punctures. Both equalities follow. The first is (A): ent(phi)/vol(phi) >= 1/c0 = log(g^2)/(2 v_tet), with equality for LR. For the second, a pseudo-Anosov class of D_3 is represented by a generic braid w (Theorem H), the class acts on the four-punctured sphere S by the matrix A of Lemma 12 up to sign and conjugacy, its entropy is log lambda(A), and the volume of its mapping torus is 2 vol(M_A) <= 2 c0 log lambda(A), with equality for s1 s2^{-1}.

## 15. Cited results

- J. Milnor, Bull. Amer. Math. Soc. 6 (1982) 9-24: volume of ideal tetrahedra (Section 1).
- Guéritaud, with Futer's appendix: Theorem G (Sections 4, 8, Lemma 12).
- [FKP11], Theorems 5.1, 5.2, 5.5: normal form and hyperbolic closed 3-braids (Sections 9, 10).
- W. Thurston's notes, Theorem 6.5.6 (Section 10); uniqueness of the hyperbolic metric (Mostow-Prasad), stated with the definitions; the figure-eight knot complement is M_{LR} with volume 2 v_tet.
- J. Birman's book, Theorem 3.11: Burau matrices and the Alexander polynomial (Sections 9, 13).
- Futer-Kalfagianni-Purcell 2008, Theorem 1.1: long fillings (Sections 11, 12, 14).
- B. Farb and D. Margalit, A Primer on Mapping Class Groups, Princeton 2012: Propositions 1.7 and 2.7, Section 9.4, Theorem 14.1 (Lemma 12, Section 14).
- Thurston's hyperbolisation of mapping tori (Section 14).

The statements of Guéritaud, [FKP11], Futer-Kalfagianni-Purcell 2008 and Kin-Kojima-Takasawa were compared with the arXiv versions. The statements from Milnor, Thurston's notes, Birman, Farb-Margalit, Penner and Otal are standard and are given from memory; their numbering should be compared with the printed sources.

## 16. Finite numerical tests (evidence only)

These are floating-point computations. No step of the proof uses them.

- (A): for the 105 cyclic syllable sequences of exponent sum at most 10 (up to rotation and reversal, which do not change volume or lambda), c0 log lambda(A) - vol(M_A) was computed by minimising D over all edge weights. It is at least 0.0540 except for the powers of LR, where it is 0 up to 2e-15 (`verify.py`, item E1). The values for -A are the same, by the exact argument in Section 8; they were not computed separately.
- (B): for the same 105 sequences and m = -2, ..., 2 (525 braids), a solver for the gluing equations of the filled bundle gave the volume of the closure. Of the 525 braids, 61 have a closure that is not hyperbolic by Theorem H, and for exactly these the solution degenerated or had volume 0 up to rounding. The other 464 satisfy the bounds of (B); the largest ratio of volume to bound is 0.8822 (rounded), for a_1 = ... = a_10 = 1 and m = -2 or 2. For D^2 s1 s2^{-1} the determinant is 1, the volume 2.828122... and the bound 4 v_tet = 4.0597.... The solver reproduces the known volumes 2.0298832, 7.3277248, 12.3509062, 17.0857095 of W_2, ..., W_5.
- (C): vol(W_n)/log det(W_n) was computed for 28 values of n between 2 and 50. It increases, from 1.2612 at n = 2 through 3.5626 (n = 5) and 4.1399 (n = 15) to 4.2112 at n = 50, and vol(W_n) < 4 n v_tet each time.
- (D): the length of b^q(x_1) in the free group of rank 5 grows by the factor 66.10 from q = 2 to q = 3; the dilatation predicted by Section 14 is 33 + sqrt(1088) = 65.985 (item E2).

The solver for (B) and (C) was a program of the research run, and its results were stored there. These two files are not part of this package, so they cannot be run again from it. The tests were repeated with SnapPy. For (B) it found a positively oriented hyperbolic structure for the same number of braids, 464 of 525, and the same largest ratio. For (C) it computed all n from 2 to 50, and the ratios increase and agree with the four printed values.

# Appendix. The arithmetic of `verify.py`

A real number is enclosed by integers (lo, hi) with lo/2^64 <= x <= hi/2^64; sums, products and quotients are rounded outward.

1. *Logarithm.* For integers p, q > 0 write p/q = 2^k r with 2/3 <= r <= 4/3. Then log(p/q) = k log 2 + 2 atanh(y), y = (r - 1)/(r + 1), |y| <= 1/5. The series sum y^{2n+1}/(2n+1) is summed on enclosures until the term is at most one unit; the rest is at most 1/(1 - 1/25) units and 2 units are added. log 2 = 2 atanh(1/3), and pi = 16 arctan(1/5) - 4 arctan(1/239), are obtained the same way.

2. *Lobachevsky function and log sin.* From sin x = x prod_{n>=1} (1 - x^2/(pi n)^2), for 0 < z <= 1/2,

       log(2 sin pi z) = log(2 pi z) - sum_{n>=1} zeta(2n) z^{2n}/n,
       Lob(pi z)/pi = z - z log(2 pi z) + sum_{n>=1} zeta(2n) z^{2n+1}/(n(2n+1)),

   the second by integrating the first. zeta(2n) = |B_{2n}| (2 pi)^{2n}/(2 (2n)!) is enclosed from exact Bernoulli numbers. 30 terms are used; as zeta(2n) < 2 and z^2 <= 1/4, the omitted terms sum to less than (8/3) 4^{-31}. For 1/2 < z < 1 use Lob(pi - x) = -Lob(x) and sin(pi - x) = sin x.

3. *Terms F.* All arguments are positive rationals with a common denominator. If one argument is at least the sum of the others (exact integer comparison), F = pi log of it by (F2); this happens for 36 distinct triples. Otherwise the program takes floating-point angles of the triangle, rounds them to positive rationals z_1, z_2, z_3 with exact sum 1 and denominator 2^56, and uses (F3) at th_k = pi z_k:

       F(A_1, A_2, A_3) <= pi [ sum_k ( Lob(pi z_k)/pi + z_k log(2 sin pi z_k) ) + max_k ( log A_k - log(2 sin pi z_k) ) ].

   This is a valid upper bound whatever the accuracy of the floating-point angles.

4. *Entropy term.* The numbers lo, hi of 7.1 are exact rationals or infinity, g = (1 + sqrt 5)/2 is enclosed through an integer square root, and the lower ends of log m(lo) and log m(hi) are used. The lower end of c0 e(s) uses the enclosure of c0 = 3 Lob(pi/3)/log g.

5. *Comparison.* For each window the upper bound of T + H - E, minus the lower bound of c0 e(s), plus the upward rounding of the rational phi-difference, is compared with -1/200 as an exact integer inequality.

The program also checks the constants (T5), the matrices of Sections 9 and 13 (T6), the formula of Lemma 13 on 525 braids (T7), the action of P on the free group as conjugation of x_2, x_3, x_4 by (x_2 x_3 x_4)^{+-2} together with the face count of Section 14 (T8), and the matrix product of Section 14 (T9). Its exit status is 0 only if all items pass.
