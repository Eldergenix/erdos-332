/-
Copyright 2026 Stefan Creadore.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
module

public import Solution
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace Erdos332

/-- Uniform density zero, stated with reciprocal integer tolerances. Testing
all finite selections is equivalent to testing the entire window. -/
def ZeroUpperBanachDensity (A : Set ℕ) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ H : ℕ, N ≤ H → ∀ t : ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, x ∈ A ∧ t ≤ x ∧ x < t+H) → m * S.card ≤ H

/-- Disjoint translates of tails force low local counts. This is the
contrapositive of the positive upper Banach density criterion. -/
theorem zero_of_unbounded {A : Set ℕ} (h : ¬ HasBoundedGaps (D_A A)) :
    ZeroUpperBanachDensity A := by
  obtain ⟨u,c,hu,sep⟩ := pack_of_unbounded h (fun _ => 0)
  intro m
  let I := Finset.range (2*m)
  let R := I.sup c
  refine ⟨u (2*m) + 2*m*R, ?_⟩
  intro H hH t S hS
  let B := S.filter (fun x => R ≤ x)
  let F := S.filter (fun x => ¬ R ≤ x)
  have hF : F.card ≤ R := by
    rw [← Finset.card_range R]
    apply Finset.card_le_card
    exact fun x hx => Finset.mem_range.mpr (Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2)
  have hsplit : B.card + F.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun x => R ≤ x)
  have hI : (I ×ˢ B).card ≤ (Finset.Ico t (t+H+u (2*m))).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 + u p.1)
    · rintro ⟨i,x⟩ hp
      obtain ⟨hi,hx⟩ := Finset.mem_product.mp hp
      have hlt : u i < u (2*m) := hu (Finset.mem_range.mp hi)
      obtain ⟨_,hl,hr⟩ := hS x (Finset.mem_filter.mp hx).1
      exact Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨i,x⟩ hp ⟨j,y⟩ hq he
      dsimp only at he
      obtain ⟨hi,hx⟩ := Finset.mem_product.mp hp
      obtain ⟨hj,hy⟩ := Finset.mem_product.mp hq
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hx
      obtain ⟨ht,hv⟩ := Finset.mem_filter.mp hy
      have ci : c i ≤ x := (Finset.le_sup (f := c) hi).trans hr
      have cj : c j ≤ y := (Finset.le_sup (f := c) hj).trans hv
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have := sep i j hlt x (hS x hs).1 y (hS y ht).1 ci cj
        omega
      · exact Prod.ext rfl (Nat.add_right_cancel he)
      · have := sep j i hgt y (hS y ht).1 x (hS x hs).1 cj ci
        omega
  rw [Finset.card_product, Nat.card_Ico, show I.card = 2*m from Finset.card_range _] at hI
  have hf := Nat.mul_le_mul_left (2*m) hF
  rw [← hsplit, Nat.mul_add]
  rw [Nat.mul_assoc] at hI
  rw [Nat.mul_assoc, Nat.mul_assoc] at hf
  rw [Nat.mul_assoc] at hH
  omega

/-- From a fixed window estimate to all long windows. -/
private theorem tile {A : Set ℕ} (w m : ℕ) (hw : 0 < w)
    (localBound : ∀ t : ℕ, ∀ S : Finset ℕ,
      (∀ x ∈ S, x ∈ A ∧ t ≤ x ∧ x < t+w) → 2 * (m*S.card) ≤ w)
    (H t : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, x ∈ A ∧ t ≤ x ∧ x < t+H) :
    2 * (m*S.card) ≤ H+w := by
  induction H using Nat.strong_induction_on generalizing t S with
  | ind H ih =>
    by_cases h : H < w
    · have := localBound t S fun x hx =>
        ⟨(hs x hx).1,(hs x hx).2.1, by have := (hs x hx).2.2; omega⟩
      omega
    let L := S.filter (fun x => x < t+w)
    let R := S.filter (fun x => ¬ x < t+w)
    have hL : 2 * (m*L.card) ≤ w := by
      apply localBound t
      intro x hx
      obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
      exact ⟨(hs x hx).1,(hs x hx).2.1,hl⟩
    have hR : 2 * (m*R.card) ≤ (H-w)+w := by
      apply ih (H-w) (by omega) (t+w)
      intro x hx
      obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
      have := hs x hx
      exact ⟨this.1,by omega,by omega⟩
    have split : L.card + R.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun x => x < t+w)
    rw [← split, Nat.mul_add]
    omega

/-- An integer bound sufficient to choose the scale for any tolerance. -/
private theorem scale (n : ℕ) : (n+2)*2^n ≤ 2*3^n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have b := Nat.mul_le_mul_right (2^n) (show (n+1+2)*2 ≤ 3*(n+2) by omega)
    rw [pow_succ, pow_succ, Nat.mul_comm (2^n) 2, ← Nat.mul_assoc]
    rw [Nat.mul_assoc 3] at b
    omega

/-- All the original two-copy examples have zero upper Banach density,
including those with syndetic recurring differences. -/
theorem example_zero {E : ℕ → ℕ} (hE : Monotone E) (h₀ : 0 < E 0) :
    ZeroUpperBanachDensity (exampleSet E) := by
  intro m
  let n := 8*m
  let w := width E n + 1
  have hb (t : ℕ) (S : Finset ℕ)
      (h : ∀ x ∈ S, x ∈ exampleSet E ∧ t ≤ x ∧ x < t+w) : 2 * (m*S.card) ≤ w := by
    obtain ⟨hc,hw⟩ := sparse hE h₀ n t S fun x hx =>
      ⟨(h x hx).1,(h x hx).2.1,by have := (h x hx).2.2; unfold w at this; omega⟩
    have a := (Nat.mul_le_mul_right (2^n) (show 8*m ≤ n+2 by unfold n; omega)).trans (scale n)
    rw [Nat.mul_assoc] at a
    have := Nat.mul_le_mul_left m hc
    unfold w
    omega
  refine ⟨w, ?_⟩
  intro H hH t S hs
  have := tile w m (Nat.succ_pos _) hb H t S hs
  omega

#print axioms zero_of_unbounded
#print axioms example_zero

end Erdos332
