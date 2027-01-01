module

public import LogRank.CanopyEasyMargin
public import LogRank.AsymClean

/-! A margin rectangle with few disagreements contains an exact rectangle within the same sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

open Abundant LogRank.Positive

omit [Fintype X] [Fintype Y] in
theorem good_rows {w : Bool} (hn : T.Nonempty)
    (he : 4*(r+1)*misses f U T w ≤ U.card*T.card) :
    ∃ V ⊆ U, U.card ≤ 2*V.card ∧ ∀ i ∈ V, 2*(r+1)*missed f T w i < T.card := by
  let V := U.filter fun i => 2*(r+1)*missed f T w i < T.card
  let E := U.filter fun i => ¬ 2*(r+1)*missed f T w i < T.card
  have hsum : V.card + E.card = U.card := card_filter_add_card_filter_not _
  have hE : E ⊆ U := filter_subset _ _
  have hx : 2*E.card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_right _ hn.card_pos
    apply le_trans _ he
    have hh : E.card*T.card ≤ 2*(r+1)*misses f U T w := by
      rw [count,mul_sum]
      calc
        _ = ∑ _ ∈ E, T.card := by rw [sum_const,smul_eq_mul]
        _ ≤ ∑ i ∈ E, 2*(r+1)*missed f T w i :=
          sum_le_sum fun _ hi => not_lt.mp (mem_filter.mp hi).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => Nat.zero_le _)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 hh).trans_eq (by ring)
  exact ⟨V,filter_subset _ _,by omega,fun _ hi => (mem_filter.mp hi).2⟩

theorem clean_inside (hf : (commMatrix f).rank ≤ r) (T : Finset Y) (w : Bool) :
    ∃ W ⊆ T, T.card ≤ 2*W.card ∧
      ∀ i, 2*(r+1)*missed f T w i < T.card → ∀ j ∈ W, f i j = w := by
  let g (i : X) (j : T) := f i j
  have hg : (commMatrix g).rank ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) id (fun j : T => j.val)).trans hf
  obtain ⟨V,hs,he⟩ := Asym.clean hg univ w
  rw [card_univ,Fintype.card_coe] at hs
  let p := Function.Embedding.subtype (fun y => y ∈ T)
  refine ⟨V.map p,?_,by rwa [card_map],?_⟩
  · intro j hj
    obtain ⟨j,_,rfl⟩ := mem_map.mp hj
    exact j.property
  intro i hi j hj
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hj
  refine he i (mem_filter.mpr ⟨mem_univ _,?_⟩) u hu
  have hm : missed g univ w i = missed f T w i := by
    rw [missed,missed,card_filter,card_filter]
    exact sum_coe_sort T (fun y => if f i y ≠ w then (1:ℕ) else 0)
  rwa [hm,card_univ,Fintype.card_coe]

end LogRank.CanopyEasy
