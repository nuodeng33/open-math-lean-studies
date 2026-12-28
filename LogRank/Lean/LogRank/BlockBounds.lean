module

public import LogRank.BlockScale
public import LogRank.BlockPlant
public import LogRank.BlockProduct

/-! The two covering budgets separate even with all product tests on all input lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open LogRankConjecture ParityGrid

variable {X Y : Type}

def Light (f : X → Y → Bool) (d : ℕ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (a : I → X) (b : J → Y)
    (t : ℕ), Even t → 0 < t → debit (fun i j => f (a i) (b j)) t ≤ d

def Large (f : X → Y → Bool) (k : ℕ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (a : I → X) (b : J → Y)
    (p : I → ℝ) (q : J → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 →
      ∃ (U : Finset I) (V : Finset J) (d : Bool),
        1 / ((k:ℝ) + 1)^2 ≤ (∑ i ∈ U, p i) * (∑ j ∈ V, q j) ∧
        ∀ i ∈ U, ∀ j ∈ V, f (a i) (b j) = d

def Family (m : ℕ) (f : X → X → Bool) [Fintype X] : Prop :=
  (4^m ≤ (commMatrix f).rank ∧ (commMatrix f).rank ≤ 2^(131328*m)) ∧
  (m*m ≤ detCommComplexity f ∧ detCommComplexity f ≤ 8192*m*m+1) ∧
  Covers f true (2^(131328*m)) ∧ (∀ k, Covers f false k → 2^(m*m) ≤ k) ∧
  Light f (262656*m+2) ∧ Large f (2^(131328*m))

theorem board_bounds (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m) :
    Family m (relation B) := by
  have hh : 2052*n = 131328*m := by omega
  have hd := relation_diag B (by omega)
  have ho := thin_ones B
  have hr := rank_ceiling B
  rw [hh] at ho hr
  refine ⟨⟨rank_floor B hn (by omega),hr⟩,
    ⟨depth_lower hn hm (rich_relation B) hd,(depth_ceiling B).trans_eq ?_⟩,
    ho,fun _ hc => cover_card hn hm (rich_relation B) hd hc,?_,?_⟩
  · rw [hn]
    ring
  · intro I J _ _ _ _ a b t ht hp
    apply (small_debit ho a b ht hp).trans_eq
    push_cast
    ring
  intro I J _ _ a b p q
  exact weighted_area ho a b p q

theorem family_exists (hm : 16 ≤ m) :
    ∃ f : Square (64*m) → Square (64*m) → Bool, Family m f := by
  obtain ⟨B⟩ := board_exists (show 0 < 64*m by omega)
  exact ⟨relation B,board_bounds B rfl hm⟩

end LogRank.BlockLift
