module

public import Original32.Imports

/-! A common neighborhood of genuine split outputs and conjugate operand pairs. -/
@[expose] public section
namespace MultiplicationBudget.Original32

open Polynomial Rank32 Chart Product24Twins Filter Topology
noncomputable section

abbrev Weights := Fin 35 → ℝ

def splitPoly (w : Weights) : ℝ[X] := wire .product24 (fun j => C (w j)) X

def pairedWeights (b : Weights) := orderedWeights Complex.I (fun j => (b j : ℂ))

lemma common_head : commonCoeffs (Fin.last 32) = 1 ∧ commonCoeffs 31 = 0 := by
  rw [commonCoeffs_eq_split]
  change (scaled false 1 (C ∘ (splitWeights : Weights)) X).coeff 32 = 1 ∧
    (scaled false 1 (C ∘ (splitWeights : Weights)) X).coeff 31 = 0
  rw [scaled_split_wire]
  have hh := Fivefold.wire_heads .product24 (splitWeights : Weights)
  exact ⟨hh.1.trans (by norm_num [splitWeights]),hh.2.trans (by norm_num [splitWeights])⟩

lemma poly_agree {w b : Weights} (h : formCoeffs false w = formCoeffs true b) :
    splitPoly w = scaled true 1 (C ∘ b) X := by
  have he : splitPoly w = scaled false 1 (C ∘ w) X := (scaled_split_wire _ _).symm
  rw [he]
  ext j
  by_cases hj : j < 33
  · exact congrFun h ⟨j,hj⟩
  rw [coeff_eq_zero_of_natDegree_lt ((scaled_degree false w).trans_lt (by omega : 32 < j)),
    coeff_eq_zero_of_natDegree_lt ((scaled_degree true b).trans_lt (by omega : 32 < j))]

lemma paired_coefficients (b : Weights) :
    (pairedWeights b 11).im = b 15 ∧
    (∀ i : Fin 4, pairedWeights b ⟨15+i.val,by omega⟩ =
      star (pairedWeights b ⟨11+i.val,by omega⟩)) := by
  constructor
  · simp [pairedWeights,orderedWeights]
  intro i
  fin_cases i <;> simp [pairedWeights,orderedWeights,sub_eq_add_neg]

lemma paired_lift (b : Weights) :
    (scaled true 1 (C ∘ b) X).map (algebraMap ℝ ℂ) =
      wire .product24 (C ∘ pairedWeights b) X := by
  let f : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom (algebraMap ℝ ℂ)
  have h := scaled_map true f (map_add f) (map_mul f) 1 (C ∘ b) X
  have hI : (C Complex.I)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  have h1 : f X = X := Polynomial.map_X _
  have hc : f ∘ C ∘ b = C ∘ (fun j => (b j : ℂ)) := by
    funext j
    exact Polynomial.map_C (algebraMap ℝ ℂ)
  rw [map_one,hc,h1,scaled_twist_wire _ hI] at h
  refine h.trans ?_
  congr 2
  funext i
  ext n
  fin_cases i <;> simp [orderedWeights,pairedWeights]

lemma split_coeffs (w : Weights) (j : Fin 33) :
    (splitPoly w).coeff j.val = formCoeffs false w j := by
  change (splitPoly w).coeff j.val = (scaled false 1 (C ∘ w) X).coeff j.val
  rw [scaled_split_wire]
  rfl

theorem actual_twins :
    ∀ᶠ v in 𝓝 commonCoeffs, ∃ (p : ℝ[X]) (w b : Weights), p.natDegree = 32 ∧
      (∀ i : Fin 33, p.coeff i.val = v i) ∧ Computes (inputs ℝ) 6 p ∧
      p = splitPoly w ∧ w 11 ≠ w 15 ∧
      p.map (algebraMap ℝ ℂ) = wire .product24 (C ∘ pairedWeights b) X ∧
      (pairedWeights b 11).im ≠ 0 ∧
      ∀ i : Fin 4, pairedWeights b ⟨15+i.val,by omega⟩ =
        star (pairedWeights b ⟨11+i.val,by omega⟩) := by
  have hn : ∀ᶠ v : R33 in 𝓝 commonCoeffs, v (Fin.last 32) ≠ 0 :=
    (isOpen_ne_fun (continuous_apply _) continuous_const).eventually_mem
      (common_head.1.trans_ne one_ne_zero)
  filter_upwards [both_types_neighborhood,hn] with v hv htop
  obtain ⟨w,b,hw,hb,h1,h2⟩ := hv
  have he (i) := (split_coeffs w i).trans (congrFun h1 i)
  have hh : (splitPoly w).coeff 32 ≠ 0 := (he (Fin.last 32)).trans_ne htop
  refine ⟨splitPoly w,w,b,natDegree_eq_of_le_of_coeff_ne_zero (wire_degree .product24 _) hh,
    he,wire_computes _ _,rfl,hw,?_,(paired_coefficients b).1.trans_ne hb,(paired_coefficients b).2⟩
  rw [poly_agree (h1.trans h2.symm),paired_lift]

end

end MultiplicationBudget.Original32
