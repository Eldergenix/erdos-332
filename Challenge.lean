/-
Copyright 2026 Stefan Creadore.
Copyright 2025 The Formal Conjectures Authors.
D_A and HasBoundedGaps adapted from Formal Conjectures, problem 332.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

namespace Erdos332

/-- All signed differences with infinitely many ordered witnesses in A. -/
def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

/-- Every half-open interval of some fixed positive integer length meets S. -/
def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

/-- For any strictly increasing shifts and any separate cutoffs, two of the sets
{a + t i + u | a ∈ A, a ≥ cut i, 0 ≤ u ≤ i} intersect. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∀ t : ℕ → ℕ, StrictMono t → ∀ cut : ℕ → ℕ,
    ∃ i j : ℕ, i < j ∧ ∃ a ∈ A, ∃ b ∈ A, cut i ≤ a ∧ cut j ≤ b ∧
      a + t i ≤ b + t j + j ∧ b + t j ≤ a + t i + i

variable {A : Set ℕ}

/-- In fact the widths of the disjoint thickened tails can be prescribed. -/
theorem pack_of_unbounded (h : ¬ HasBoundedGaps (D_A A)) (w : ℕ → ℕ) :
    ∃ t cut : ℕ → ℕ, StrictMono t ∧ ∀ i j : ℕ, i < j →
      ∀ a ∈ A, ∀ b ∈ A, cut i ≤ a → cut j ≤ b →
        a + t i + w i < b + t j ∨ b + t j + w j < a + t i := by sorry

/-- A structural answer to the sufficient-condition question. -/
theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by sorry

/-- The condition is also necessary, with no density assumption. -/
theorem packing_iff (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by sorry

/-- A finite subset of A built by ordered binary splits, with left endpoint l,
right endpoint r and largest consecutive jump p. At a split the jump dominates
both child peaks and is at most the shorter child span plus E of that span. -/
inductive Block (A : Set ℕ) (E : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | point {x} (hx : x ∈ A) : Block A E x x 0
  | join {l u v r p q} (left : Block A E l u p) (right : Block A E v r q)
      (sep : u < v) (lp : p ≤ v-u) (rp : q ≤ v-u)
      (bridge : v-u ≤ min (u-l) (r-v) + E (min (u-l) (r-v))) :
      Block A E l r (v-u)

/-- Arbitrarily wide blocks can be found beyond every cutoff. -/
def HasBlocks (A : Set ℕ) (E : ℕ → ℕ) : Prop :=
  ∀ L R : ℕ, ∃ l r p : ℕ, R ≤ l ∧ l + L ≤ r ∧ Block A E l r p

variable {E : ℕ → ℕ} {l r p u v q K : ℕ}

/-- Two blocks in compatible size ranges fill the difference of their hulls
up to intervals of K consecutive integers. -/
theorem cross (hE : ∀ n, E n ≤ K)
    (X : Block A E l r p) (Y : Block A E u v q)
    (hx : p ≤ v-u+K) (hy : q ≤ r-l+K)
    (z : ℤ) (lo : (l:ℤ) - v < z + K) (hi : z ≤ (r:ℤ) - u) :
    ∃ a ∈ A, ∃ b ∈ A, l ≤ a ∧ a ≤ r ∧ u ≤ b ∧ b ≤ v ∧
      z ≤ (a:ℤ)-b ∧ (a:ℤ)-b < z + K := by sorry

/-- Bounded additive error K forces every K consecutive integers to contain
a recurrent difference. The blocks may have different shapes at every cutoff. -/
theorem blocks_bound (hK : 0 < K) (hE : ∀ n, E n ≤ K) (h : HasBlocks A E) (z : ℤ) :
    ∃ s ∈ D_A A, z ≤ s ∧ s < z + (K : ℤ) := by sorry

/-- Hull length of the binary construction with prescribed jump excess E.
At the next level the jump between copies is W + E W for W = width E n. -/
def width (E : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 3 * width E n + E (width E n)

/-- The finite sets in the construction start at zero and keep the old set as
their left copy. The right copy is a translate of the left one. -/
def row (E : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => row E n ∪ (row E n).image (fun x => 2 * width E n + E (width E n) + x)

/-- The union of all finite stages. -/
def exampleSet (E : ℕ → ℕ) : Set ℕ := {x | ∃ n, x ∈ row E n}

/-- The construction contains blocks arbitrarily far out, since a high unused
digit translates an entire earlier stage. -/
theorem example_blocks (hE : Monotone E) (h₀ : 0 < E 0) :
    HasBlocks (exampleSet E) E := by sorry

/-- The same open interval is avoided by all differences, including the ones
that occur only once. -/
theorem example_gap (hE : Monotone E) (n : ℕ) (a b : ℕ)
    (ha : a ∈ exampleSet E) (hb : b ∈ exampleSet E) :
    a ≤ b + width E n ∨ b + width E n + E (width E n) ≤ a := by sorry

/-- Optimal window size for the constructed set. The same example tests all K. -/
theorem optimal (hE : Monotone E) (h₀ : 0 < E 0) (K : ℕ) :
    (∀ z : ℤ, ∃ d ∈ D_A (exampleSet E), z ≤ d ∧ d < z + (K : ℤ)) ↔
      ∀ n, E n ≤ K := by sorry

/-- Exactly the bounded nondecreasing positive error functions give a
universal sufficient condition for bounded gaps. -/
theorem sharp (hE : Monotone E) (h₀ : 0 < E 0) :
    (∀ S : Set ℕ, HasBlocks S E → HasBoundedGaps (D_A S)) ↔
      ∃ K : ℕ, ∀ n, E n ≤ K := by sorry

/-- Uniform sparsity. A window of width Wₙ contains at most 2ⁿ points,
while its length Wₙ + 1 is at least (3ⁿ + 1)/2. -/
theorem sparse (hE : Monotone E) (h₀ : 0 < E 0) (n t : ℕ) (S : Finset ℕ)
    (h : ∀ x ∈ S, x ∈ exampleSet E ∧ t ≤ x ∧ x ≤ t + width E n) :
    S.card ≤ 2^n ∧ 3^n ≤ 2 * width E n + 1 := by sorry

/-- For unit excess every signed integer occurs infinitely often. -/
theorem full : D_A (exampleSet (fun _ => 1)) = Set.univ := by sorry

end Erdos332
