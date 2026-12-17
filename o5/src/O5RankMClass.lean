module

public import O5RankMPhysical

@[expose] public section

/-! The manuscript's general grouped bound sqrt(|[ρ]|m)/d on the true
uniform logit tensor, including all widths and zero logits. -/
open Finset CategoryTheory MAIS.SelectionSupport MAIS.SelectionNonzeroLimit MAIS.SelectionRadial
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]

theorem label_positions_card (k : Key G) :
    (positions (labelOf G) k).card = k.val.card := by
  classical
  have h : ((positions (labelOf G) k).image
      (Subtype.val : Species G → G → ℂ)) = k.val := by
    obtain ⟨χ,hχ,hk⟩ := Finset.mem_image.mp k.2
    ext ψ
    simp only [Finset.mem_image,positions,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rw [← congrArg Subtype.val hi]
      change i.val ∈ paired G i.val
      simp [paired]
    · intro hψ
      rw [← hk] at hψ
      have hψ' : ψ ∈ chars G := by
        have he : ψ = χ ∨ ψ = star χ := by simpa only [paired,Finset.mem_insert,Finset.mem_singleton] using hψ
        rcases he with rfl | rfl
        · exact hχ
        · exact conjugate_mem hχ
      refine ⟨⟨ψ,hψ'⟩,Subtype.ext ?_,rfl⟩
      exact ((paired_eq_iff_mem χ ψ).mpr hψ).symm.trans hk
  rw [← h,Finset.card_image_of_injective _ Subtype.val_injective]

theorem degree_eq_value_at_one (i : Species G) : (dim G i.val : ℂ) = i.val 1 := by
  obtain ⟨V,hV,hC⟩ := ((chars_iff G i.val).mp i.2).1
  rw [dim_correct G i.2 V hV hC,← hC,FDRep.char_one]

def classDegree (k : Key G) := dim G (label_surj k).choose.val

theorem degree_eq_classDegree {k : Key G} {i : Species G} (hi : labelOf G i = k) :
    dim G i.val = classDegree k := by
  let j := (label_surj k).choose
  have hj : labelOf G j = k := (label_surj k).choose_spec
  have h : paired G j.val = paired G i.val := congrArg Subtype.val (hj.trans hi.symm)
  have hm := (paired_eq_iff_mem j.val i.val).mp h
  classical
  simp only [paired,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with he | he
  · exact congrArg (dim G) he
  · have h1 := degree_eq_value_at_one i
    have h2 := degree_eq_value_at_one j
    rw [he] at h1
    change (dim G (star j.val):ℂ) = star (j.val 1) at h1
    rw [← h2,star_natCast] at h1
    change dim G i.val = dim G j.val
    rw [he]
    exact_mod_cast h1

theorem classDegree_pos (k : Key G) : 0 < classDegree k := by
  let j := (label_surj k).choose
  obtain ⟨V,hV,hC⟩ := ((chars_iff G j.val).mp j.2).1
  letI := hV
  unfold classDegree
  rw [dim_correct G j.2 V hV hC]
  exact simple_rank_pos V

theorem grouped_physical_rankM_bound (q : Params I G) (activation : Bool) (k : Key G) :
    spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (physicalCentered activation q) k ≤
      Real.sqrt ((k.val.card : ℝ)*(Fintype.card I : ℝ)) / (classDegree k : ℝ) := by
  let a : ℝ := Fintype.card I
  let n : ℝ := logitNorm (physicalCentered activation q)
  let d : ℝ := classDegree k
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hd : 0 < d := Nat.cast_pos.mpr (classDegree_pos k)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  let C := Real.sqrt a / d
  have hC : 0 ≤ C := div_nonneg (Real.sqrt_nonneg _) hd.le
  have hp (i : Species G) (hi : i ∈ positions (labelOf G) k) :
      ‖characterPairing (physicalCentered activation q) i.val‖ / n ≤ C := by
    by_cases hZ : n=0
    · simpa [hZ] using hC
    · have hn' : 0 < n := lt_of_le_of_ne hn (Ne.symm hZ)
      have hi' : labelOf G i = k := (Finset.mem_filter.mp hi).2
      have hp0 := physical_rankM_bound activation q i
      rw [degree_eq_classDegree hi'] at hp0
      refine (div_le_iff₀ hn').mpr (hp0.trans_eq ?_)
      change Real.sqrt a * n / d = Real.sqrt a / d * n
      rw [mul_div_right_comm]
  unfold spectralWeight classWeight
  change Real.sqrt (∑ i ∈ positions (labelOf G) k,
    (‖characterPairing (physicalCentered activation q) i.val‖ / n)^2) ≤ _
  have HH : (∑ i ∈ positions (labelOf G) k, (‖characterPairing (physicalCentered activation q) i.val‖ / n)^2)
      ≤ (k.val.card : ℝ)*C^2 := by
    calc
      _ ≤ ∑ _ ∈ positions (labelOf G) k, C^2 := Finset.sum_le_sum fun i hi =>
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hn) (hp i hi) 2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,label_positions_card]
  calc
    _ ≤ Real.sqrt ((k.val.card : ℝ)*C^2) := Real.sqrt_le_sqrt HH
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hC,
        Real.sqrt_mul (Nat.cast_nonneg _)]
      exact mul_div_assoc _ _ _ |>.symm

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.grouped_physical_rankM_bound
