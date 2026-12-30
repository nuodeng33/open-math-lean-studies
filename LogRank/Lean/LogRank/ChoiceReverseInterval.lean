module

public import LogRank.ChoiceReverseFixed
public import LogRank.ChoiceLeafExact

/-! Both rank bounds refer to the actual input matrix. For every positive
budget, the approximate and exact losses are bracketed between two
explicit functions of the original communication depth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open LogRankConjecture JointAddress JointSelect
open scoped Classical
variable {X Y : Type} {s r b k j : ℕ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

omit [Fintype X] in
theorem tower_floor (hs : 1 ≤ s) (f : X → Y → Bool) (j : ℕ) :
    2^(4*s-1) ≤ (commMatrix (tower f s j)).rank := by
  induction j with
  | zero => exact exact_floor hs
  | succ j ih => exact ih.trans (rank_lower f (tower f s j))

theorem tower_interval (hr : (commMatrix f).rank ≤ r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ r ∧ detCommComplexity g ≤ detCommComplexity f ∧
      ∀ b ≤ gain r (detCommComplexity f), ∀ s : ℕ, 64 ≤ s →
        let F := tower g s (rounds b)
        2^(4*s-1) ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ 2^(4*s+overhead r b) ∧
        b ≤ detCommComplexity F ∧
        detCommComplexity F ≤ 4*s+4+3*rounds b*detCommComplexity f ∧
        ∀ k ≤ 2^(s-32), Resists F k b ∧ ¬ ProductRate.Patch F k b ∧
          (1 ≤ k → b < onset F k ∧ onset F k ≤ exactLoss F k ∧
            exactLoss F k ≤ detCommComplexity F + 1) := by
  obtain ⟨I,J,_,_,_,_,l,e,hr',hd,hm⟩ := fixed_gain hr
  refine ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,l,e,hr',hd,?_⟩
  intro b hb s hs F
  let g := fun i j => f (l i) (e j)
  have hu := tower_size (by omega : 1 ≤ s) g (rounds b)
  have hF : ∀ k ≤ 2^(s-32), Resists F k b :=
    fun _ hk => tower_for_gain hs hk (hm b hb)
  refine ⟨tower_floor (by omega) g _,tower_rank (by omega) hr' _,
    JointAddress.depth (hF 1 (Nat.one_le_pow _ _ (by decide))),
    hu.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _),?_⟩
  intro k hk
  have h := hF k hk
  refine ⟨h,h.no_patch,fun hk' => ?_⟩
  obtain ⟨_,_,h₁,h₂,h₃⟩ := onset_bounds F hk'
  exact ⟨onset_gt hk' h,h₁,h₂.trans h₃⟩

end LogRank.ChoiceTree
