/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith

/-!
# Tables and loops of the certificate checker

Tables of natural numbers packed into one natural number, and bounded loops with values in `Bool`.
They are written so that the kernel evaluates them with its arithmetic on natural numbers.
-/

@[expose] public section

namespace StableKnotVolume

/-- The number with the digits `l` in base `2 ^ s`, lowest digit first. -/
def pack (s : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun r _ n => Nat.add r (Nat.mul (Nat.pow 2 s) n)) l

/-- The entry `i` of a table with entries of 28 bits. -/
def get28 (N i : ℕ) : ℕ := Nat.land (Nat.shiftRight N (Nat.mul 28 i)) 268435455

/-- The entry `i` of a table with entries of 40 bits. -/
def get40 (N i : ℕ) : ℕ := Nat.land (Nat.shiftRight N (Nat.mul 40 i)) 1099511627775

/-- The position of `(a, b, c)`, with entries from `1` to `6`, in lexicographic order. -/
def ix3 (a b c : ℕ) : ℕ := Nat.sub (Nat.add c (Nat.mul 6 (Nat.add b (Nat.mul 6 a)))) 43

/-- The position of `(a, b, c, d)`, with entries from `1` to `6`, in lexicographic order. -/
def ix4 (a b c d : ℕ) : ℕ :=
  Nat.sub (Nat.add d (Nat.mul 6 (Nat.add c (Nat.mul 6 (Nat.add b (Nat.mul 6 a)))))) 259

/-- The position of `(a, b, c, d, e)`, with entries from `1` to `6`, in lexicographic order. -/
def ix5 (a b c d e : ℕ) : ℕ :=
  Nat.sub (Nat.add e (Nat.mul 6 (Nat.add d (Nat.mul 6 (Nat.add c
    (Nat.mul 6 (Nat.add b (Nat.mul 6 a)))))))) 1555

/-- The test `p` for all numbers below `n`. -/
def allTo (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun k r => p k && r) n

/-- The test `p` for the numbers from `2` to `6`. -/
def all5 (p : ℕ → Bool) : Bool := p 2 && (p 3 && (p 4 && (p 5 && p 6)))

/-- The test `p` for the numbers from `1` to `6`. -/
def all6 (p : ℕ → Bool) : Bool := p 1 && all5 p

/-- A successful `allTo n p` means that `p k` holds for all `k < n`. -/
theorem allTo_spec {n : ℕ} {p : ℕ → Bool} (h : allTo n p = true) : ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have h' : (p n && allTo n p) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih h'.2 k hk
    · exact h'.1

/-- A successful `all5 p` means that `p k` holds for `2 ≤ k ≤ 6`. -/
theorem all5_spec {p : ℕ → Bool} (h : all5 p = true) {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ 6) :
    p k = true := by
  simp only [all5, Bool.and_eq_true] at h
  obtain ⟨a, b, c, d, e⟩ := h
  interval_cases k <;> assumption

/-- A successful `all6 p` means that `p k` holds for `1 ≤ k ≤ 6`. -/
theorem all6_spec {p : ℕ → Bool} (h : all6 p = true) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 6) :
    p k = true := by
  simp only [all6, all5, Bool.and_eq_true] at h
  obtain ⟨z, a, b, c, d, e⟩ := h
  interval_cases k <;> assumption

end StableKnotVolume
