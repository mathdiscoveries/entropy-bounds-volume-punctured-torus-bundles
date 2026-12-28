/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.CertFanData
public import EntropyBoundsVolumePuncturedTorusBundles.CertFanDataR
public import EntropyBoundsVolumePuncturedTorusBundles.CertGrid
public import EntropyBoundsVolumePuncturedTorusBundles.CertHingeData
public import EntropyBoundsVolumePuncturedTorusBundles.CertHingeDataR
public import EntropyBoundsVolumePuncturedTorusBundles.CertPotentialData
public import EntropyBoundsVolumePuncturedTorusBundles.CertWeightData

/-!
# The checker of the window certificate

The tests are functions with values in `Bool` that use only arithmetic on natural numbers.
Logarithms of weights are integer multiples of `10 ^ (-7)` with the offset `2 ^ 24`, logarithms of
products of two weights have the offset `2 ^ 25`, and the bounds of the terms are divided by `π`.
-/

@[expose] public section

namespace StableKnotVolume

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul

/-! ## The tables -/

/-- The logarithm of the weight `P x y z`. -/
def lP (x y z : ℕ) : ℕ := get28 tabP (ix3 x y z)

/-- The logarithm of the weight `L x y z j`. For `y = 6` and `j = 2` it belongs to `R x 6 z`. -/
def lL (x y z j : ℕ) : ℕ := get28 tabL (ix4 x y z j)

/-- An upper bound of the logarithm of `L x 6 z 1 + P x 6 z` for `j = 1`, and of `R x 6 z + P x 6 z`
for `j = 2`. -/
def lU (x z j : ℕ) : ℕ := get28 tabU (ix3 x z j)

/-- The potential. -/
def pot (w x y z v : ℕ) : ℕ := get28 tabF (ix5 w x y z v)

/-! ## Interpolation -/

/-- `4096` times the value at `t / 4096` of the piecewise linear function with the table `N`. -/
def itp (N t : ℕ) : ℕ :=
  (4096 -ₙ Nat.mod t 4096) *ₙ get28 N (Nat.div t 4096) +ₙ
    Nat.mod t 4096 *ₙ get28 N (Nat.succ (Nat.div t 4096))

/-- `1024` times the value at `q / 1024` of the piecewise linear function with the table of
logarithms. -/
def itpLog (q : ℕ) : ℕ :=
  (1024 -ₙ Nat.mod q 1024) *ₙ get28 tabLog (Nat.div q 1024) +ₙ
    Nat.mod q 1024 *ₙ get28 tabLog (Nat.succ (Nat.div q 1024))

/-- The test `1 ≤ q / 1024 < 899`. -/
def okLogArg (q : ℕ) : Bool := Nat.ble 1024 q && Nat.ble (Nat.div q 1024) 898

/-! ## One term -/

/-- The test of the bound `v` at the point `(t₁, t₂, t₃) / 2 ^ 20` of the angle simplex. -/
def okPoint (a b c v t₁ t₂ t₃ s : ℕ) : Bool :=
  Nat.ble (a *ₙ 4096 +ₙ s) (v *ₙ 4096 +ₙ itp tabSig t₁) &&
    (Nat.ble (b *ₙ 4096 +ₙ s) (v *ₙ 4096 +ₙ itp tabSig t₂) &&
      Nat.ble (c *ₙ 4096 +ₙ s) (v *ₙ 4096 +ₙ itp tabSig t₃))

/-- The test of a bound with the interpolated tables. -/
def okTriangle (a b c v t₁ t₂ : ℕ) : Bool :=
  Nat.ble 4096 t₁ && (Nat.ble 4096 t₂ && (Nat.ble (t₁ +ₙ t₂) 1044480 &&
    (Nat.ble 1 (Nat.mod t₁ 4096 +ₙ Nat.mod t₂ 4096 +ₙ Nat.mod (1048576 -ₙ (t₁ +ₙ t₂)) 4096) &&
      okPoint a b c v t₁ t₂ (1048576 -ₙ (t₁ +ₙ t₂))
        (itp tabGam t₁ +ₙ itp tabGam t₂ +ₙ itp tabGam (1048576 -ₙ (t₁ +ₙ t₂))))))

/-- The test of the bound `v` for a term with the logarithms `a, b, c`. The number `p` is
`2 ^ 20 t₁ + t₂` for a point of the angle simplex, or `0` for a degenerate triangle. -/
def okTerm (a b c v p : ℕ) : Bool :=
  cond (Nat.beq p 0)
    (Nat.ble (a +ₙ 6931473) c && (Nat.ble (b +ₙ 6931473) c && Nat.ble c v))
    (okTriangle a b c v (Nat.shiftRight p 20) (Nat.land p 1048575))

/-- The test of the entries of `tabU`. -/
def okU (x z j : ℕ) : Bool :=
  okLogArg (get28 tabUq (ix3 x z j)) &&
  (Nat.ble (get28 tabUq (ix3 x z j)) 262144 &&
  (Nat.ble ((lL x 6 z j +ₙ lg 128 +ₙ 2) *ₙ 1024)
    (lP x 6 z *ₙ 1024 +ₙ itpLog (get28 tabUq (ix3 x z j))) &&
  (Nat.ble 1 (get28 tabUj (ix3 x z j)) && (Nat.ble (get28 tabUj (ix3 x z j)) 899 &&
  Nat.ble ((lP x 6 z +ₙ lg (get28 tabUj (ix3 x z j)) +ₙ 2) *ₙ (1024 *ₙ get28 tabUj (ix3 x z j)) +ₙ
      10000000 *ₙ (get28 tabUq (ix3 x z j) +ₙ 131072))
    ((lU x z j +ₙ lg 128) *ₙ (1024 *ₙ get28 tabUj (ix3 x z j)) +ₙ
      10000000 *ₙ (1024 *ₙ get28 tabUj (ix3 x z j)))))))

/-! ## Families of terms -/

/-- The term of a syllable of class 2. -/
def okT2 (w x z v : ℕ) : Bool :=
  okTerm (2 *ₙ lP x 2 z) (2 *ₙ lL x 2 z 1) (lP w x 2 +ₙ lP 2 z v)
    (get28 tabT2 (ix4 w x z v)) (get40 angT2 (ix4 w x z v))

/-- The first term of a syllable of class `y ≥ 3`. -/
def okTL (y w x z : ℕ) : Bool :=
  okTerm (2 *ₙ lP x y z) (2 *ₙ lL x y z 1)
    (lP w x y +ₙ cond (Nat.beq y 6) (lU x z 1) (lL x y z 2))
    (get28 tabTL (ix4 y w x z)) (get40 angTL (ix4 y w x z))

/-- The last term of a syllable of class `y ≥ 3`. -/
def okTR (y x z v : ℕ) : Bool :=
  okTerm (2 *ₙ lP x y z) (2 *ₙ lL x y z (cond (Nat.beq y 6) 2 (y -ₙ 1)))
    (cond (Nat.beq y 6) (lU x z 2) (lL x y z (y -ₙ 2)) +ₙ lP y z v)
    (get28 tabTR (ix4 y x z v)) (get40 angTR (ix4 y x z v))

/-- The inner term `j` of a syllable of class `y`. -/
def okTM (y j x z : ℕ) : Bool :=
  okTerm (2 *ₙ lP x y z) (2 *ₙ lL x y z j) (lL x y z (j -ₙ 1) +ₙ lL x y z (Nat.succ j))
    (get28 tabTM (ix3 (y +ₙ j -ₙ 5) x z)) (get40 angTM (ix3 (y +ₙ j -ₙ 5) x z))

/-- The encoded logarithm of the weight just before the pivot of the next syllable. For `y = 1` this
is the pivot of the previous syllable, else the last inner weight of the middle syllable. -/
def lLast (w x y z : ℕ) : ℕ :=
  cond (Nat.beq y 1) (lP w x y) (lL x y z (cond (Nat.beq y 6) 2 (y -ₙ 1)))

/-- The encoded logarithm of the weight just after the pivot of the next syllable. For `z = 1` this
is the pivot of the syllable after it, else the first inner weight of the next syllable. -/
def lFirst (y z v u : ℕ) : ℕ := cond (Nat.beq z 1) (lP z v u) (lL y z v 1)

/-- The bound of the hinge term. -/
def vHinge (w x y z v u : ℕ) : ℕ :=
  cond (Nat.beq y 1)
    (cond (Nat.beq z 1) (get28 tabH1 (ix4 x v w u)) (get28 tabH2 (ix4 x z v w)))
    (cond (Nat.beq z 1) (get28 tabH3 (ix4 x y v u)) (get28 tabH4 (ix4 x y z v)))

/-- The point of the angle simplex for the hinge term. -/
def aHinge (w x y z v u : ℕ) : ℕ :=
  cond (Nat.beq y 1)
    (cond (Nat.beq z 1) (get40 angH1 (ix4 x v w u)) (get40 angH2 (ix4 x z v w)))
    (cond (Nat.beq z 1) (get40 angH3 (ix4 x y v u)) (get40 angH4 (ix4 x y z v)))

/-- The hinge term. -/
def okHinge (w x y z v u : ℕ) : Bool :=
  okTerm (2 *ₙ lP x y z) (2 *ₙ lP y z v) (lLast w x y z +ₙ lFirst y z v u)
    (vHinge w x y z v u) (aHinge w x y z v u)

/-! ## One window -/

/-- The bound of the fan terms. -/
def vFan (w x y z v : ℕ) : ℕ :=
  match y with
  | 1 => 0
  | 2 => get28 tabT2 (ix4 w x z v)
  | 3 => get28 tabTL (ix4 3 w x z) +ₙ get28 tabTR (ix4 3 x z v)
  | 4 => get28 tabTL (ix4 4 w x z) +ₙ get28 tabTR (ix4 4 x z v) +ₙ get28 tabTM (ix3 1 x z)
  | 5 => get28 tabTL (ix4 5 w x z) +ₙ get28 tabTR (ix4 5 x z v) +ₙ
      (get28 tabTM (ix3 2 x z) +ₙ get28 tabTM (ix3 3 x z))
  | _ => get28 tabTL (ix4 6 w x z) +ₙ get28 tabTR (ix4 6 x z v)

/-- The sum of the encoded logarithms that are subtracted, with the factor `2 π`, in the volume term
of a window. For `y ≤ 5` they belong to the pivot and all inner weights of the middle syllable, for
class `6` only to the pivot and the first and the last inner weight. -/
def lEdges (x y z : ℕ) : ℕ :=
  match y with
  | 1 => lP x 1 z
  | 2 => lP x 2 z +ₙ lL x 2 z 1
  | 3 => lP x 3 z +ₙ (lL x 3 z 1 +ₙ lL x 3 z 2)
  | 4 => lP x 4 z +ₙ (lL x 4 z 1 +ₙ lL x 4 z 2 +ₙ lL x 4 z 3)
  | 5 => lP x 5 z +ₙ (lL x 5 z 1 +ₙ lL x 5 z 2 +ₙ lL x 5 z 3 +ₙ lL x 5 z 4)
  | _ => lP x 6 z +ₙ (lL x 6 z 1 +ₙ lL x 6 z 2)

/-- For `1 ≤ x ≤ 6`, the number `10 ^ 9 / (x + 1 / g)`, rounded down, where `g` is the golden
ratio. -/
def invSlope (x : ℕ) : ℕ :=
  match x with
  | 1 => 618033988
  | 2 => 381966011
  | 3 => 276393202
  | 4 => 216542364
  | 5 => 177998211
  | _ => 151102276

/-- An interval `[a / b, c / d]`. -/
structure Ends where
  /-- The numerator of the lower end. -/
  a : ℕ
  /-- The denominator of the lower end. -/
  b : ℕ
  /-- The numerator of the upper end. -/
  c : ℕ
  /-- The denominator of the upper end. -/
  d : ℕ

/-- The interval of `1 / (n + T)` for `T` in the interval `s` and `n` of the class `k`. -/
def Ends.step (k : ℕ) (s : Ends) : Ends :=
  ⟨cond (Nat.beq k 6) 0 s.d, cond (Nat.beq k 6) 1 (k *ₙ s.d +ₙ s.c), s.b, k *ₙ s.b +ₙ s.a⟩

/-- The interval of `1 / t` for the classes `z, v, u`. -/
def tailEnds (z v u : ℕ) : Ends := Ends.step z (Ends.step v (Ends.step u ⟨0, 1, 1, 1⟩))

/-- `2 ^ 17 (A + B T) / (C + 10 ^ 9 T)` at `T = a / b`, rounded down. -/
def ratio (A B C a b : ℕ) : ℕ :=
  Nat.div ((A *ₙ b +ₙ B *ₙ a) *ₙ 131072) (C *ₙ b +ₙ 1000000000 *ₙ a)

/-- `ratio` for the slopes of the classes `w, x, y`. -/
def ratioAt (w x y a b : ℕ) : ℕ :=
  ratio ((x *ₙ 1000000000 +ₙ invSlope w) *ₙ y +ₙ 1000000000) (x *ₙ 1000000000 +ₙ invSlope w)
    (y *ₙ 1000000000 +ₙ Nat.succ (invSlope x)) a b

/-- The smaller of two numbers. -/
def least (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

/-- A lower bound of `2 ^ 17` times the argument of the logarithm in the entropy term. -/
def entropyArg (w x y z v u : ℕ) : ℕ :=
  least (ratioAt w x y (tailEnds z v u).a (tailEnds z v u).b)
    (ratioAt w x y (tailEnds z v u).c (tailEnds z v u).d)

/-- The inequality of a window, where `q` is the value of `entropyArg`. -/
def okCost (w x y z v u q : ℕ) : Bool :=
  Nat.ble 131072 q && (Nat.ble (Nat.div q 1024) 898 &&
    Nat.ble ((vFan w x y z v +ₙ vHinge w x y z v u +ₙ pot w x y z v +ₙ 15916) *ₙ 1024000000 +ₙ
        671358 *ₙ (1024 *ₙ (lg 128 +ₙ 2)))
      ((2 *ₙ lEdges x y z +ₙ pot x y z v u) *ₙ 1024000000 +ₙ 671358 *ₙ itpLog q))

/-- The test of a window; the window `(1, 1, 1, 1, 1, 1)` is skipped. -/
def okWindow (w x y z v u : ℕ) : Bool :=
  Nat.beq (w *ₙ (x *ₙ (y *ₙ (z *ₙ (v *ₙ u))))) 1 ||
    okCost w x y z v u (entropyArg w x y z v u)

/-- The test of all windows that start with `w, x`. -/
def okWindows (w x : ℕ) : Bool :=
  all6 fun y => all6 fun z => all6 fun v => all6 fun u => okWindow w x y z v u

end StableKnotVolume
