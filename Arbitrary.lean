/-
Copyright 2026 Stefan Creadore.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
module

public import Solution

@[expose] public section

namespace Erdos332.Arbitrary

/-- No positive difference of points of S lies strictly between s and s + k. -/
def Hole (S : Set ℕ) (s k : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≤ b + s ∨ b + s + k ≤ a

/-- A block rooted at 0 that can be inserted into any translate.
We keep a strict margin between peak and span to allow padding. -/
structure Row (E : ℕ → ℕ) where
  pts : Set ℕ
  len : ℕ
  peak : ℕ
  pos : 0 < peak
  room : peak < len
  inside : ∀ a ∈ pts, a ≤ len
  insert : ∀ (A : Set ℕ) (t : ℕ), (∀ x ∈ pts, t + x ∈ A) →
    Block A E t (t+len) peak

variable {E : ℕ → ℕ}

/-- Preserve old points and every hole ending no higher than the old peak. -/
def Keeps (X Y : Row E) : Prop :=
  X.pts ⊆ Y.pts ∧ X.peak ≤ Y.peak ∧
  ∀ s k, s+k ≤ X.peak → Hole X.pts s k → Hole Y.pts s k

private theorem refl (X : Row E) : Keeps X X :=
  ⟨Set.Subset.rfl, le_rfl, fun _ _ _ h => h⟩

private theorem trans {X Y Z : Row E} (h : Keeps X Y) (j : Keeps Y Z) :
    Keeps X Z :=
  ⟨h.1.trans j.1, h.2.1.trans j.2.1, fun s k hk hs =>
    j.2.2 s k (hk.trans h.2.1) (h.2.2 s k hk hs)⟩

private def seed (h : 0 < E 0) : Row E where
  pts := Set.Iic 2
  len := 2
  peak := 1
  pos := by decide
  room := by decide
  inside := fun _ ha => ha
  insert := by
    intro A t ht
    have a := Block.point (E := E) (show t ∈ A from ht 0 (by decide))
    have b := Block.point (E := E) (ht 1 (by decide))
    have c := Block.point (E := E) (ht 2 (by decide))
    have ab : Block A E t (t+1) 1 := by
      simpa using Block.join a b (by omega) (by omega) (by omega) (by simp; omega)
    simpa using Block.join ab c (by omega) (by omega) (by omega) (by simp; omega)

/-- Place Y after X with a jump g. -/
private def combine (X Y : Row E) (g : ℕ)
    (hx : X.peak ≤ g) (hy : Y.peak ≤ g)
    (hb : g ≤ min X.len Y.len + E (min X.len Y.len)) : Row E where
  pts := X.pts ∪ (fun u => X.len + g + u) '' Y.pts
  len := X.len + g + Y.len
  peak := g
  pos := X.pos.trans_le hx
  room := by have := X.room; omega
  inside := by
    rintro a (ha | ⟨b,hb',rfl⟩)
    · have := X.inside a ha
      omega
    · have := Y.inside b hb'
      change X.len + g + b ≤ _
      omega
  insert := by
    intro A t ht
    have L := X.insert A t fun x h => ht x (Or.inl h)
    have R := Y.insert A (t + (X.len + g)) (by
      intro y h
      rw [Nat.add_assoc]
      exact ht _ (Or.inr ⟨y,h,rfl⟩))
    have hpos := X.pos
    have step := Block.join L R (by omega) (by omega) (by omega) (by
      rw [show t + (X.len + g) - (t+X.len) = g by omega]
      simpa using hb)
    rw [show t + (X.len + g) - (t+X.len) = g by omega, Nat.add_assoc t (X.len + g)] at step
    exact step

/-- Differences within a copy are unchanged. Cross differences have size at least g. -/
private theorem joined_hole {X Y : Row E} {s k g : ℕ}
    (hx : X.peak ≤ g) (hy : Y.peak ≤ g)
    (hb : g ≤ min X.len Y.len + E (min X.len Y.len))
    (h : s+k ≤ g) (hX : Hole X.pts s k) (hY : Hole Y.pts s k) :
    Hole (combine X Y g hx hy hb).pts s k := by
  rintro a (ha | ⟨u,hu,rfl⟩) b (hb' | ⟨v,hv,rfl⟩)
  · exact hX a ha b hb'
  all_goals dsimp only
  · have := X.inside a ha
    omega
  · have := X.inside b hb'
    omega
  · have := hY u hu v hv
    omega

/-- Append r copies of X to an already padded row, using a constant jump. -/
private theorem append (X Y : Row E) (g : ℕ) (ht : Keeps X Y)
    (hs : X.len ≤ Y.len) (hy : Y.peak ≤ g) (hg : g ≤ X.len) (r : ℕ) :
    ∃ Z : Row E, Keeps X Z ∧ Z.peak ≤ g ∧ Z.len = Y.len + r*(X.len+g) := by
  induction r with
  | zero => exact ⟨Y,ht,hy,by simp⟩
  | succ r ih =>
    obtain ⟨Z,hZ,hp,hl⟩ := ih
    have hx := ht.2.1.trans hy
    have hb : g ≤ min Z.len X.len + E (min Z.len X.len) := by omega
    refine ⟨combine Z X g hp hx hb, ⟨fun _ ha => Or.inl (hZ.1 ha), hx, ?_⟩, le_rfl, ?_⟩
    · intro s k hk hh
      exact joined_hole hp hx hb (hk.trans hx) (hZ.2.2 s k hk hh) hh
    · change Z.len + g + X.len = _
      rw [Nat.succ_mul]
      omega

/-- All sufficiently large spans are attainable. Use consecutive increments
D and D+1, in that order so that the peak never decreases. -/
private theorem pad (X : Row E) (s : ℕ)
    (hs : X.len + (X.len+X.peak)*(X.len+X.peak) ≤ s) :
    ∃ Y : Row E, Keeps X Y ∧ Y.len = s := by
  let D := X.len + X.peak
  let t := s - X.len
  let q := t / D
  let r := t % D
  have hp := X.pos
  have hr := X.room
  have hd : 0 < D := by unfold D; omega
  have hdq : D ≤ q := (Nat.le_div_iff_mul_le hd).mpr
    (show D * D ≤ t by unfold D t; omega)
  have hrd : r < D := Nat.mod_lt t hd
  have htt : r + D*q = t := Nat.mod_add_div t D
  obtain ⟨Y,hY,hy,hl⟩ := append X X X.peak (refl X) le_rfl le_rfl hr.le (q-r)
  obtain ⟨Z,hZ,_,hz⟩ := append X Y (X.peak+1) hY (by omega) (by omega) hr r
  refine ⟨Z,hZ,?_⟩
  change Y.len = X.len + (q-r)*D at hl
  rw [← Nat.add_assoc] at hz
  change Z.len = Y.len + r*(D+1) at hz
  have hv : (q-r)*D + r*D = D*q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm]
  rw [Nat.mul_succ] at hz
  unfold t at htt
  omega

/-- A large value of E can be required beyond any given threshold. -/
private theorem spike (hu : ∀ b, ∃ s, b < E s) (n L : ℕ) :
    ∃ s, L ≤ s ∧ n < E s := by
  obtain ⟨s,hs⟩ := hu ((Finset.range L).sup E + n)
  refine ⟨s,?_,by omega⟩
  by_contra! hl
  have := Finset.le_sup (f := E) (Finset.mem_range.mpr hl)
  omega

/-- At step n create a fresh hole, and a block past the cutoff n.
Both requirements survive passage to the ultimate union. -/
private theorem step (hu : ∀ b, ∃ s, b < E s) (n : ℕ) (X : Row E) :
    ∃ Z : Row E, Keeps X Z ∧
      (∃ s, s + (n+1) ≤ Z.peak ∧ Hole Z.pts s (n+1)) ∧
      ∀ A : Set ℕ, Z.pts ⊆ A →
        ∃ l r p : ℕ, n ≤ l ∧ l + n ≤ r ∧ Block A E l r p := by
  obtain ⟨s,hs,he⟩ := spike hu n (X.len + (X.len+X.peak)*(X.len+X.peak)+n)
  obtain ⟨Y,hY,hl⟩ := pad X s (by omega)
  let g := s + E s
  have hg : s + (n+1) ≤ g := by unfold g; omega
  have hp := Y.room
  have hy : Y.peak ≤ g := by omega
  have hb : g ≤ min Y.len Y.len + E (min Y.len Y.len) := by
    rw [min_self, hl]
  let Z := combine Y Y g hy hy hb
  refine ⟨Z, trans hY ?_, ⟨s,hg,?_⟩,?_⟩
  · refine ⟨fun _ ha => Or.inl ha,hy,?_⟩
    intro u v hv h
    exact joined_hole hy hy hb (hv.trans hy) h h
  · have h : Hole Y.pts s (n+1) := by
      intro a ha b _
      have := Y.inside a ha
      omega
    exact joined_hole hy hy hb hg h h
  · intro A hA
    refine ⟨Y.len+g,Y.len+g+Y.len,Y.peak,by omega,by omega,?_⟩
    exact Y.insert A _ (fun y h => hA (Or.inr ⟨y,h,rfl⟩))

/-- Unbounded E with a positive value at zero admits a single set whose
blocks witness all cutoffs but whose recurring differences have unbounded gaps. -/
theorem counterexample (h₀ : 0 < E 0) (hu : ∀ b, ∃ s, b < E s) :
    ∃ A : Set ℕ, HasBlocks A E ∧ ¬ HasBoundedGaps (D_A A) := by
  choose next hn using step hu
  let X : ℕ → Row E := Nat.rec (seed h₀) next
  have hX : ∀ i j, i ≤ j → Keeps (X i) (X j) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact refl _
    | succ j _ ih => exact trans ih (hn j (X j)).1
  let A := {x | ∃ n, x ∈ (X n).pts}
  refine ⟨A,?_,?_⟩
  · intro L R
    let n := max L R
    have hsub : (next n (X n)).pts ⊆ A := fun _ hx => ⟨n+1,hx⟩
    obtain ⟨l,r,p,h₁,h₂,h⟩ := (hn n (X n)).2.2 A hsub
    exact ⟨l,r,p,by unfold n at h₁; omega,by unfold n at h₂; omega,h⟩
  · rintro ⟨K,_,hK⟩
    obtain ⟨s,hp,hole⟩ := (hn K (X K)).2.1
    obtain ⟨d,hd,dl,dr⟩ := hK ((s:ℤ)+1)
    obtain ⟨⟨a,b⟩,⟨i,hi⟩,⟨j,hj⟩,he⟩ := Set.Infinite.nonempty hd
    let m := max (K+1) (max i j)
    have hm := hX (K+1) m (le_max_left _ _)
    have ha := (hX i m ((le_max_left i j).trans (le_max_right _ _))).1 hi
    have hb := (hX j m ((le_max_right i j).trans (le_max_right _ _))).1 hj
    have := hm.2.2 s (K+1) hp hole a ha b hb
    omega

private theorem singleton {A : Set ℕ} {l r p : ℕ} (h₀ : E 0 = 0)
    (h : Block A E l r p) : l = r := by
  induction h with
  | point => rfl
  | join _ _ _ _ _ h i j =>
    rw [i,j] at h
    simp [h₀] at h
    omega

/-- Sharp universal classification for every allowance, including zero at
the origin and arbitrarily irregular growth. -/
theorem classification (E : ℕ → ℕ) :
    (∀ A : Set ℕ, HasBlocks A E → HasBoundedGaps (D_A A)) ↔
      E 0 = 0 ∨ ∃ K, ∀ n, E n ≤ K := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨A,hA,hno⟩ := counterexample (Nat.pos_of_ne_zero hn.1) hn.2
    exact hno (h A hA)
  · rintro (h | ⟨K,h⟩) A hA
    · obtain ⟨l,r,p,_,hl,B⟩ := hA 1 0
      have := singleton h B
      omega
    · exact ⟨K+1,by omega,blocks_bound (by omega) (fun n => (h n).trans (by omega)) hA⟩

#print axioms classification

end Erdos332.Arbitrary
