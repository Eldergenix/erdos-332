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

private theorem flip {z : ℤ} (hz : z ∈ D_A A) : -z ∈ D_A A := by
  intro h
  apply hz
  apply (Set.Finite.image Prod.swap h).subset
  rintro ⟨a,b⟩ ⟨ha,hb,hz'⟩
  exact ⟨(b,a), ⟨hb,ha, show (b:ℤ) - a = -z by omega⟩, rfl⟩

/-- Avoiding all recurrent differences on a finite interval is uniform on a tail. -/
private theorem avoid {l r : ℤ}
    (h : ∀ d ∈ D_A A, l ≤ d → d ≤ r → False) :
    ∃ R : ℕ, ∀ a ∈ A, ∀ b ∈ A, R ≤ b → l ≤ (a:ℤ) - b → (a:ℤ) - b ≤ r → False := by
  let pairs (d : ℤ) := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1:ℤ) - p.2 = d}
  have fin : ∀ d ∈ Set.Icc l r, (pairs d).Finite := by
    intro d hd
    by_contra hn
    exact h d hn hd.1 hd.2
  obtain ⟨B, hB⟩ := (((Set.finite_Icc l r).biUnion fin).image Prod.snd).bddAbove
  refine ⟨B+1, fun a ha b hb hbig hl hr => ?_⟩
  have hle : b ≤ B := hB ⟨(a,b), Set.mem_iUnion₂.mpr
    ⟨(a:ℤ)-b, ⟨hl,hr⟩, ha,hb,rfl⟩, rfl⟩
  omega

private theorem hole (h : ¬ HasBoundedGaps (D_A A)) (L : ℕ) :
    ∃ s : ℕ, ∀ d ∈ D_A A, (s:ℤ) ≤ d → d ≤ (s:ℤ) + L → False := by
  have h' : ¬ ∀ z : ℤ, ∃ s ∈ D_A A, z ≤ s ∧ s < z + ((2*L+2 : ℕ):ℤ) :=
    fun ht => h ⟨2*L+2, by omega, ht⟩
  obtain ⟨z,hz⟩ := not_forall.mp h'
  by_cases hc : z + L ≤ 0
  · refine ⟨(-z-L).toNat, fun d hd h₁ h₂ => hz ⟨-d,flip hd,by omega,by omega⟩⟩
  · refine ⟨z.toNat, fun d hd h₁ h₂ => hz ⟨d,hd,by omega,by omega⟩⟩

/-- In fact the widths of the disjoint thickened tails can be prescribed. -/
theorem pack_of_unbounded (h : ¬ HasBoundedGaps (D_A A)) (w : ℕ → ℕ) :
    ∃ t cut : ℕ → ℕ, StrictMono t ∧ ∀ i j : ℕ, i < j →
      ∀ a ∈ A, ∀ b ∈ A, cut i ≤ a → cut j ≤ b →
        a + t i + w i < b + t j ∨ b + t j + w j < a + t i := by
  choose s hs using hole h
  choose R hR using fun L => avoid (hs L)
  let W (n : ℕ) := (Finset.range (n+1)).sup w
  let t : ℕ → ℕ := Nat.rec 0 fun n p => p + W (n+1) + s (p + 2*W (n+1) + 1) + 1
  have ht (n : ℕ) : t (n+1) = t n + W (n+1) + s (t n + 2*W (n+1) + 1) + 1 := rfl
  have hm : StrictMono t := strictMono_nat_of_lt_succ fun n => by rw [ht]; omega
  -- The extra unit enforces strict increase, so include it in the hole's width.
  refine ⟨t, Nat.rec 0 (fun n _ => R (t n + 2*W (n+1) + 1)), hm, ?_⟩
  rintro i (_|j) hij a ha b hb _ hcut
  · omega
  have hi := hm.monotone (show i ≤ j by omega)
  have wi : w i ≤ W (j+1) := Finset.le_sup (f := w) (Finset.mem_range.mpr (by omega))
  have wj : w (j+1) ≤ W (j+1) := Finset.le_sup (f := w) (Finset.mem_range.mpr (by omega))
  by_contra hn
  rw [ht] at hn
  exact hR (t j + 2*W (j+1) + 1) a ha b hb hcut (by omega) (by omega)

/-- A structural answer to the sufficient-condition question. -/
theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  intro h
  by_contra hn
  obtain ⟨t,cut,ht,hp⟩ := pack_of_unbounded hn id
  obtain ⟨i,j,hij,a,ha,b,hb,hi,hj,h₁,h₂⟩ := h t ht cut
  rcases hp i j hij a ha b hb hi hj with hlt | hlt
  · exact (not_lt_of_ge h₂) hlt
  · exact (not_lt_of_ge h₁) hlt

/-- The condition is also necessary, with no density assumption. -/
theorem packing_iff (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  refine ⟨erdos_332 A, ?_⟩
  rintro ⟨M,hM,h⟩ t _ cut
  obtain ⟨d,hd,hd₁,hd₂⟩ := h ((t (M+1):ℤ) - t M)
  by_contra hn
  let B := cut M + cut (M+1) + d.natAbs
  apply hd
  apply ((Set.finite_Iic B).image (fun b : ℕ => ((d+b).toNat,b))).subset
  rintro ⟨a,b⟩ ⟨ha,hb,he⟩
  have hc : ¬ (cut M ≤ a ∧ cut (M+1) ≤ b) :=
    fun h' => hn ⟨M,M+1,by omega,a,ha,b,hb,h'.1,h'.2,by omega,by omega⟩
  refine ⟨b, show b ≤ B by unfold B; omega, ?_⟩
  exact Prod.ext (show (d+b).toNat = a by omega) rfl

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

private theorem bounds (h : Block A E l r p) : l ≤ r ∧ p ≤ r-l := by
  induction h with
  | point => omega
  | join _ _ _ _ _ _ ih jh => omega

/-- Two blocks in compatible size ranges fill the difference of their hulls
up to intervals of K consecutive integers. -/
theorem cross (hE : ∀ n, E n ≤ K)
    (X : Block A E l r p) (Y : Block A E u v q)
    (hx : p ≤ v-u+K) (hy : q ≤ r-l+K)
    (z : ℤ) (lo : (l:ℤ) - v < z + K) (hi : z ≤ (r:ℤ) - u) :
    ∃ a ∈ A, ∃ b ∈ A, l ≤ a ∧ a ≤ r ∧ u ≤ b ∧ b ≤ v ∧
      z ≤ (a:ℤ)-b ∧ (a:ℤ)-b < z + K := by
  induction m : (r-l) + (v-u) using Nat.strong_induction_on generalizing l r p u v q with
  | ind m ih =>
    have hX := bounds X
    have hY := bounds Y
    rcases le_or_gt q p with h | h
    · cases X with
      | point ha =>
        cases Y with
        | point hb => exact ⟨_,ha,_,hb,by omega⟩
        | join => omega
      | @join a b c d i j L R _ _ _ _ =>
        have bl := bounds L
        have br := bounds R
        have he := hE (min (b-l) (r-c))
        by_cases ht : z ≤ (b:ℤ)-u
        · obtain ⟨x,hx',y,hy',hh⟩ :=
            ih _ (by omega) L Y (by omega) (by omega) lo ht rfl
          exact ⟨x,hx',y,hy',by omega⟩
        · obtain ⟨x,hx',y,hy',hh⟩ :=
            ih _ (by omega) R Y (by omega) (by omega) (by omega) hi rfl
          exact ⟨x,hx',y,hy',by omega⟩
    · cases Y with
      | point => omega
      | @join a b c d i j L R _ _ _ _ =>
        have bl := bounds L
        have br := bounds R
        have he := hE (min (b-u) (v-c))
        by_cases ht : z ≤ (r:ℤ)-c
        · obtain ⟨x,hx',y,hy',hh⟩ :=
            ih _ (by omega) X R (by omega) (by omega) lo ht rfl
          exact ⟨x,hx',y,hy',by omega⟩
        · obtain ⟨x,hx',y,hy',hh⟩ :=
            ih _ (by omega) X L (by omega) (by omega) (by omega) hi rfl
          exact ⟨x,hx',y,hy',by omega⟩

/-- Bounded additive error K forces every K consecutive integers to contain
a recurrent difference. The blocks may have different shapes at every cutoff. -/
theorem blocks_bound (hK : 0 < K) (hE : ∀ n, E n ≤ K) (h : HasBlocks A E) (z : ℤ) :
    ∃ s ∈ D_A A, z ≤ s ∧ s < z + (K : ℤ) := by
  by_contra hn
  obtain ⟨R,hR⟩ := avoid (A := A) (l := z) (r := z+K-1)
    (fun d hd hl hr => hn ⟨d,hd,hl,by omega⟩)
  obtain ⟨a,b,p,ha,hb,B⟩ := h z.natAbs R
  have hp := bounds B
  obtain ⟨x,hx,y,hy,hh⟩ := cross hE B B (by omega) (by omega) z (by omega) (by omega)
  exact hR x hx y hy (by omega) (by omega) (by omega)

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

private theorem width_mono (E : ℕ → ℕ) : Monotone (width E) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [width]
  omega

private theorem wide (hE : Monotone E) (h₀ : 0 < E 0) (n : ℕ) : n ≤ width E n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [width]
    have := hE (Nat.zero_le (width E n))
    omega

private theorem row_mono (E : ℕ → ℕ) : Monotone (row E) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [row]
  exact Finset.subset_union_left

private theorem inside {n x : ℕ} (hx : x ∈ row E n) : x ≤ width E n := by
  induction n generalizing x with
  | zero => simpa [row, width] using hx
  | succ n ih =>
    rw [row] at hx
    rw [width]
    rcases Finset.mem_union.mp hx with h | h
    · have := ih h
      omega
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      have := ih hb
      omega

private theorem build (hE : Monotone E) (h₀ : 0 < E 0) (n t : ℕ)
    (h : ∀ x ∈ row E n, t+x ∈ A) :
    ∃ p ≤ width E n, Block A E t (t + width E n) p := by
  induction n generalizing t with
  | zero =>
    simpa [width] using Block.point (E := E) (show t ∈ A by simpa [row] using h)
  | succ n ih =>
    let W := width E n
    let O := 2 * W + E W
    rw [row] at h
    obtain ⟨p,hp,L⟩ := ih t fun x hx => h x (Finset.mem_union_left _ hx)
    have hr : ∀ x ∈ row E n, t+O+x ∈ A := by
      intro x hx
      rw [Nat.add_assoc]
      exact h _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
    obtain ⟨q,hq,R⟩ := ih (t+O) hr
    have he : 0 < E W := h₀.trans_le (hE (Nat.zero_le W))
    have ho : O = 2 * W + E W := rfl
    have hw : width E (n+1) = O + W := by rw [width]; change 3*W+E W = _; omega
    rw [hw, ← Nat.add_assoc]
    change p ≤ W at hp
    change q ≤ W at hq
    change Block A E t (t+W) p at L
    change Block A E (t+O) (t+O+W) q at R
    refine ⟨_, ?_, Block.join L R (by omega) (by omega) (by omega) ?_⟩
    · omega
    · rw [show min (t+W-t) (t+O+W-(t+O)) = W by omega]
      omega

/-- The construction contains blocks arbitrarily far out, since a high unused
digit translates an entire earlier stage. -/
theorem example_blocks (hE : Monotone E) (h₀ : 0 < E 0) :
    HasBlocks (exampleSet E) E := by
  intro L R
  let n := L + R
  let t := 2 * width E n + E (width E n)
  have hall : ∀ x ∈ row E n, t+x ∈ exampleSet E := by
    intro x hx
    refine ⟨n+1, ?_⟩
    rw [row]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  obtain ⟨p,_,B⟩ := build hE h₀ n t hall
  have hn : L+R ≤ width E n := wide hE h₀ n
  exact ⟨t,t+width E n,p,by unfold t; omega,by omega,B⟩

private theorem stage_gap (hE : Monotone E) (n m : ℕ) {a b : ℕ}
    (ha : a ∈ row E m) (hb : b ∈ row E m) :
    a ≤ b + width E n ∨ b + width E n + E (width E n) ≤ a := by
  induction m generalizing a b with
  | zero => left; have := inside ha; rw [width] at this; omega
  | succ m ih =>
    by_cases h : m+1 ≤ n
    · left; have := (inside ha).trans (width_mono E h); omega
    have hw := width_mono E (show n ≤ m by omega)
    have he := hE hw
    rw [row] at ha hb
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact ih ha hb
      · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
        have := inside ha
        omega
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_union.mp hb with hb | hb
      · have := inside hb
        omega
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
        have := ih hx hy
        omega

/-- The same open interval is avoided by all differences, including the ones
that occur only once. -/
theorem example_gap (hE : Monotone E) (n : ℕ) (a b : ℕ)
    (ha : a ∈ exampleSet E) (hb : b ∈ exampleSet E) :
    a ≤ b + width E n ∨ b + width E n + E (width E n) ≤ a := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact stage_gap hE n (max i j) (row_mono E (le_max_left _ _) hi)
    (row_mono E (le_max_right _ _) hj)

/-- Optimal window size for the constructed set. The same example tests all K. -/
theorem optimal (hE : Monotone E) (h₀ : 0 < E 0) (K : ℕ) :
    (∀ z : ℤ, ∃ d ∈ D_A (exampleSet E), z ≤ d ∧ d < z + (K : ℤ)) ↔
      ∀ n, E n ≤ K := by
  constructor
  · intro hK n
    obtain ⟨d,hd,hl,hr⟩ := hK ((width E n:ℤ)+1)
    obtain ⟨⟨a,b⟩,ha,hb,he⟩ := Set.Infinite.nonempty hd
    have hgap := example_gap hE n a b ha hb
    have hle := hE (wide hE h₀ n)
    omega
  · exact fun hK => blocks_bound (h₀.trans_le (hK 0)) hK (example_blocks hE h₀)

/-- Exactly the bounded nondecreasing positive error functions give a
universal sufficient condition for bounded gaps. -/
theorem sharp (hE : Monotone E) (h₀ : 0 < E 0) :
    (∀ S : Set ℕ, HasBlocks S E → HasBoundedGaps (D_A S)) ↔
      ∃ K : ℕ, ∀ n, E n ≤ K := by
  constructor
  · intro h
    obtain ⟨K,_,hK⟩ := h _ (example_blocks hE h₀)
    exact ⟨K,(optimal hE h₀ K).mp hK⟩
  · rintro ⟨K,hK⟩ S h
    exact ⟨K,h₀.trans_le (hK 0),blocks_bound (h₀.trans_le (hK 0)) hK h⟩

private theorem one_copy (hE : Monotone E) (h₀ : 0 < E 0) (n m t : ℕ) :
    ∃ c, ∀ x ∈ row E m, t ≤ x → x ≤ t + width E n →
      ∃ y ∈ row E n, c + y = x := by
  induction m generalizing t with
  | zero =>
    exact ⟨0, fun x hx _ _ => ⟨x, row_mono E (Nat.zero_le n) hx, zero_add x⟩⟩
  | succ m ih =>
    by_cases h : m+1 ≤ n
    · exact ⟨0, fun x hx _ _ => ⟨x, row_mono E h hx, zero_add x⟩⟩
    have hw := width_mono E (show n ≤ m by omega)
    have he := hE (Nat.zero_le (width E m))
    let O := 2 * width E m + E (width E m)
    by_cases ht : t ≤ width E m
    · obtain ⟨c,hc⟩ := ih t
      refine ⟨c, fun x hx hl hr => hc x ?_ hl hr⟩
      rw [row] at hx
      rcases Finset.mem_union.mp hx with h | h
      · exact h
      · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
        omega
    · obtain ⟨c,hc⟩ := ih (t-O)
      refine ⟨O+c, ?_⟩
      intro x hx hl hr
      rw [row] at hx
      rcases Finset.mem_union.mp hx with h | h
      · have := inside h
        omega
      · obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp h
        change O+y = x at hxy
        obtain ⟨z,hz,heq⟩ := hc y hy (by omega) (by omega)
        exact ⟨z, hz, by omega⟩

/-- Uniform sparsity. A window of width Wₙ contains at most 2ⁿ points,
while its length Wₙ + 1 is at least (3ⁿ + 1)/2. -/
theorem sparse (hE : Monotone E) (h₀ : 0 < E 0) (n t : ℕ) (S : Finset ℕ)
    (h : ∀ x ∈ S, x ∈ exampleSet E ∧ t ≤ x ∧ x ≤ t + width E n) :
    S.card ≤ 2^n ∧ 3^n ≤ 2 * width E n + 1 := by
  have stage : ∃ m, S ⊆ row E m := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert x T _ ih =>
      obtain ⟨i,hi⟩ := (h x (Finset.mem_insert_self _ _)).1
      obtain ⟨j,hj⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      exact ⟨max i j, Finset.insert_subset (row_mono E (le_max_left _ _) hi)
        (Finset.Subset.trans hj (row_mono E (le_max_right _ _)))⟩
  have size (k : ℕ) : (row E k).card ≤ 2^k ∧ 3^k ≤ 2 * width E k + 1 := by
    induction k with
    | zero => simp [row, width]
    | succ k ih =>
      rw [row, width, pow_succ, pow_succ]
      have he := hE (Nat.zero_le (width E k))
      refine ⟨(Finset.card_union_le _ _).trans ?_, by omega⟩
      exact (Nat.add_le_add ih.1 (Finset.card_image_le.trans ih.1)).trans (by omega)
  obtain ⟨m,hm⟩ := stage
  obtain ⟨c,hc⟩ := one_copy hE h₀ n m t
  have sub : S ⊆ (row E n).image (fun y => c+y) := fun x hx =>
    Finset.mem_image.mpr (hc x (hm hx) (h x hx).2.1 (h x hx).2.2)
  exact ⟨(Finset.card_le_card sub).trans (Finset.card_image_le.trans (size n).1), (size n).2⟩

/-- For unit excess every signed integer occurs infinitely often. -/
theorem full : D_A (exampleSet (fun _ => 1)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨d,hd,hl,hr⟩ := blocks_bound (K := 1) (by decide) (fun _ => le_rfl)
    (example_blocks (E := fun _ => 1) (fun _ _ _ => le_rfl) (by decide)) z
  rwa [show z = d by omega]

#print axioms pack_of_unbounded
#print axioms erdos_332
#print axioms packing_iff
#print axioms cross
#print axioms blocks_bound
#print axioms example_blocks
#print axioms example_gap
#print axioms optimal
#print axioms sharp
#print axioms sparse
#print axioms full

end Erdos332
