module

public import LogRank.FrontierTraining

/-! A frequent set of short lists of restricted rank gives a large flat. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}

variable {C : ℕ}

theorem flat [Fintype X] [Nonempty X] [Fintype Y] (M : Matrix X Y ℝ)
    (hn : 0 < n) (S : Finset (Fin r → X)) (hs : Fintype.card X^r ≤ C*S.card)
    (hc : C*2^r ≤ D^n) (hl : ∀ a ∈ S, (M.submatrix a id).rank+n ≤ r) :
    ∃ A : Finset X, Fintype.card X ≤ D*A.card ∧
      (M.submatrix (Subtype.val : ↥A → X) id).rank ≤ r-n := by
  classical
  have hp : S.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((Nat.pow_pos Fintype.card_pos).trans_le hs))
  obtain ⟨e,U,_,hu,hfit⟩ := positions (M := M) (n := n) hp hl
  have hx := hs.trans (Nat.mul_le_mul_left _ hu)
  rw [← mul_assoc] at hx
  obtain ⟨x,V,hv,hv'⟩ := leave e U hx
  let A := univ.filter fun z : X => M.row z ∈ learned M e x
  refine ⟨A,product_lower hn _ V hv
    hc ?_,?_⟩
  · intro v h i
    obtain ⟨a,ha,hav,he⟩ := hv' v h
    rw [← hav]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change M.row (a (e i)) ∈ learned M e x
    rw [← learned_eq M e a x he]
    exact hfit a ha i
  let N := M.submatrix (fun i : ↥(train e) => x i) id
  have hh : Submodule.span ℝ (Set.range (M.submatrix (Subtype.val : ↥A → X) id).row) ≤
      Submodule.span ℝ (Set.range N.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact (mem_filter.mp z.property).2
  have hm := Submodule.finrank_mono hh
  rw [finrank_span_range_row,finrank_span_range_row] at hm
  exact hm.trans (N.rank_le_card_height.trans
    ((Fintype.card_coe _).trans (train_card e)).le)

end LogRank.Frontier
