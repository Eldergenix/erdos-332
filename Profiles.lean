/-
Copyright 2026 Stefan Creadore.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
module

public import Solution
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Erdos332.Profiles

/-- A disjoint packing with the prescribed widths. -/
def Packable (A : Set ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ t cut : ℕ → ℕ, StrictMono t ∧ ∀ i j : ℕ, i < j →
    ∀ a ∈ A, ∀ b ∈ A, cut i ≤ a → cut j ≤ b →
      a + t i + w i < b + t j ∨ b + t j + w j < a + t i

/-- The large width must occur at the later of the two chosen indices. -/
theorem obstruction {A : Set ℕ} {w : ℕ → ℕ}
    (hw : ∀ C, ∃ j, C < w j) (h : HasBoundedGaps (D_A A)) : ¬ Packable A w := by
  obtain ⟨M,_,hM⟩ := h
  rintro ⟨t,cut,_,hp⟩
  obtain ⟨j,hj⟩ := hw (w 0 + M)
  have hpos : 0 < j := Nat.pos_of_ne_zero (by intro he; subst j; omega)
  obtain ⟨d,hd,hl,hr⟩ := hM ((t j:ℤ) - t 0)
  let B := cut 0 + cut j + d.natAbs
  apply hd
  apply ((Set.finite_Iic B).image (fun b : ℕ => ((d+b).toNat,b))).subset
  rintro ⟨a,b⟩ ⟨ha,hb,he⟩
  have hc : ¬ (cut 0 ≤ a ∧ cut j ≤ b) := by
    rintro ⟨h₁,h₂⟩
    rcases hp 0 j hpos a ha b hb h₁ h₂ with hk | hk <;> omega
  refine ⟨b, show b ≤ B by unfold B; omega, ?_⟩
  exact Prod.ext (show (d+b).toNat = a by omega) rfl

/-- Distance modulus for a prescribed width bound C. -/
def period (C : ℕ) := 2*C + 2

/-- Every number in the middle residue class occurs as a pair distance
at arbitrarily large indices, by unpairing the index. -/
def distance (C n : ℕ) := period C * (Nat.unpair n).1 + (C+1)

/-- Start of pair n. The next pair is separated by a jump of n + 1. -/
def start (C : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => start C n + distance C n + n + 1

/-- The same example works simultaneously for every profile bounded by C. -/
def pairs (C : ℕ) : Set ℕ :=
  {a | ∃ n, a = start C n ∨ a = start C n + distance C n}

private theorem start_mono (C : ℕ) : StrictMono (start C) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [start]
  omega

private theorem sep (C : ℕ) {m n : ℕ} (h : m < n) :
    start C m + distance C m + m < start C n := by
  have hl := (start_mono C).monotone (show m+1 ≤ n by omega)
  rw [start] at hl
  omega

private theorem occurs (C k : ℕ) :
    ((period C * k + (C+1) : ℕ) : ℤ) ∈ D_A (pairs C) := by
  intro h
  obtain ⟨B,hB⟩ := (Set.Finite.image Prod.snd h).bddAbove
  let n := Nat.pair k (B+1)
  have hi : B+1 ≤ n := Nat.right_le_pair _ _
  have hn : n ≤ start C n := (start_mono C).id_le n
  have hd : distance C n = period C * k + (C+1) := by
    simp [distance, n]
  have hle : start C n ≤ B := hB
    ⟨(start C n + distance C n, start C n),
      ⟨⟨n, Or.inr rfl⟩, ⟨n, Or.inl rfl⟩, by omega⟩, rfl⟩
  omega

private theorem signed (C : ℕ) (k : ℤ) :
    (period C : ℤ) * k + (C+1 : ℕ) ∈ D_A (pairs C) := by
  cases k with
  | ofNat n =>
    simpa using occurs C n
  | negSucc n =>
    intro h
    apply occurs C n
    apply (Set.Finite.image Prod.swap h).subset
    rintro ⟨a,b⟩ ⟨ha,hb,he⟩
    refine ⟨(b,a), ⟨hb,ha,?_⟩, rfl⟩
    change (b:ℤ) - a = (period C : ℤ) * (-((n:ℤ) + 1)) + (C+1 : ℕ)
    rw [mul_neg, mul_add, mul_one]
    rw [Nat.cast_add, Nat.cast_mul] at he
    have eq : (period C : ℤ) = 2*(C:ℤ)+2 := by simp [period]
    omega

/-- Every interval of length 2C+2 meets the recurring differences. -/
theorem pairs_syndetic (C : ℕ) : HasBoundedGaps (D_A (pairs C)) := by
  have hq : 0 < period C := by unfold period; omega
  refine ⟨period C,hq,?_⟩
  intro z
  let u : ℤ := z - ((C+1 : ℕ) : ℤ)
  let q : ℤ := period C
  have h : 0 < q := by unfold q; omega
  have ha := Int.emod_nonneg (-u) (ne_of_gt h)
  have hb := Int.emod_lt_of_pos (-u) h
  have he := Int.emod_add_mul_ediv (-u) q
  refine ⟨_,signed C (-((-u) / q)),?_⟩
  change z ≤ q * -((-u) / q) + (C+1 : ℕ) ∧ q * -((-u) / q) + (C+1 : ℕ) < z+q
  rw [mul_neg]
  unfold u at *
  omega

/-- Shifts by multiples of 2C+2 and explicit cutoffs give a packing. -/
theorem pairs_packable {w : ℕ → ℕ} (C : ℕ) (hw : ∀ j, w j ≤ C) :
    Packable (pairs C) w := by
  have hq : 0 < period C := by unfold period; omega
  have ht : StrictMono (fun i => period C * i) :=
    fun _ _ hij => Nat.mul_lt_mul_of_pos_left hij hq
  refine ⟨_,fun j => start C (period C*j + C + 1),ht,?_⟩
  rintro i j hij a ⟨n,ha⟩ b ⟨m,hb⟩ _ hcut
  change start C (period C*j + C + 1) ≤ b at hcut
  have hm : period C*j + C + 1 ≤ m := by
    by_contra! h
    have := sep C h
    omega
  have hi := hw i
  have hj := hw j
  have d := Nat.mul_le_mul_left (period C) (show i+1 ≤ j by omega)
  rw [Nat.mul_succ] at d
  have eq : period C = 2*C + 2 := rfl
  by_contra hn
  have hab : b < a := by omega
  have hmn : m = n := by
    rcases lt_trichotomy m n with lt | eq' | gt
    · have := sep C lt
      omega
    · exact eq'
    · have := sep C gt
      omega
  subst n
  unfold distance at ha hb
  by_cases h : i + (Nat.unpair m).1 < j
  · have hl := Nat.mul_le_mul_left (period C)
      (show i + (Nat.unpair m).1 + 1 ≤ j by omega)
    rw [Nat.mul_succ, Nat.mul_add] at hl
    omega
  · have hl := Nat.mul_le_mul_left (period C) (le_of_not_gt h)
    rw [Nat.mul_add] at hl
    omega

/-- A prescribed sequence tests syndeticity for all sets exactly when it
is unbounded. There is no monotonicity hypothesis on the sequence. -/
theorem profile_iff (w : ℕ → ℕ) :
    (∀ A : Set ℕ, HasBoundedGaps (D_A A) ↔ ¬ Packable A w) ↔
      ∀ C, ∃ j, C < w j := by
  constructor
  · intro h C
    by_contra! hw
    exact (h _).mp (pairs_syndetic C) (pairs_packable C hw)
  · intro hw A
    refine ⟨obstruction hw, ?_⟩
    intro hn
    by_contra h
    exact hn (pack_of_unbounded h w)

#print axioms profile_iff

end Erdos332.Profiles
