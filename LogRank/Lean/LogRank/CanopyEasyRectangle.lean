module

public import LogRank.CanopyEasyCount

/-! Return monochromatic subsets of the original domains with separate size guarantees. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

theorem rectangle (h : Canopy.Fit f U T c x y) (hf : (commMatrix f).rank ≤ r)
    (hl : 16 ≤ n) (hr : r+1 ≤ 2^n) (hu : (c⁻¹)^2 ≤ (u:ℝ)) :
    ∃ V ⊆ U, ∃ W ⊆ T, ∃ b : Bool, V.Nonempty ∧ W.Nonempty ∧
      U.card ≤ 2^(2^42*n^4*u)*V.card ∧ T.card ≤ 2^(80*n)*W.card ∧
      ∀ i ∈ V, ∀ j ∈ W, f i j = b := by
  obtain ⟨V,W,b,hv,hw,hh⟩ := on_subtype h hf hl hr hu
  let l := Function.Embedding.subtype (fun x => x ∈ U)
  let e := Function.Embedding.subtype (fun y => y ∈ T)
  have hn : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (h.row.card_pos.trans_le hv))
  have hm : W.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (h.col.card_pos.trans_le hw))
  refine ⟨V.map l,?_,W.map e,?_,b,hn.map,hm.map,by rwa [card_map],by rwa [card_map],?_⟩
  · intro i hi
    obtain ⟨i,_,rfl⟩ := mem_map.mp hi
    exact i.property
  · intro j hj
    obtain ⟨j,_,rfl⟩ := mem_map.mp hj
    exact j.property
  intro i hi j hj
  obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
  obtain ⟨j,hj',rfl⟩ := mem_map.mp hj
  exact hh _ hi' _ hj'

omit [Fintype X] in
theorem log_bound {s : ℕ} (hn : U.Nonempty) (hv : V.Nonempty)
    (h : U.card ≤ 2^s*V.card) : log ((U.card:ℝ) / V.card) ≤ (s:ℝ) := by
  have hl : (U.card:ℝ) / V.card ≤ (2:ℝ)^s := by
    rw [div_le_iff₀ (card_real hv),← Nat.cast_ofNat (n := 2),← Nat.cast_pow,← Nat.cast_mul]
    exact Nat.cast_le.mpr h
  apply (log_le_log (div_pos (card_real hn) (card_real hv)) hl).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) (by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])

end LogRank.CanopyEasy
