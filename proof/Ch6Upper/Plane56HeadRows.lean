module
public import Ch6Upper.Plane56Readout
public import WeightedDilation

@[expose] public section

/-! Reconstruction of the whole centered coefficient vector. The three
    bottom rows use registers already present before the final product. -/
namespace Ch6Upper.Plane56
open Ch6Upper.BoxInverse JetWords.LowPlane ChapterSixVolume Polynomial MultiplicationBudget
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

abbrev rowsPoly (x : VecN 55) : ℝ[X] := centeredPoly 56 x

theorem low_rows (x : VecN 55) (i : Fin 55) : (rowsPoly x).coeff i.val = x i := by
  unfold rowsPoly centeredPoly
  rw [coeff_add,finsetSum_coeff,coeff_X_pow,ite_eq_right (by omega : i.val ≠ 56),zero_add]
  rw [Finset.sum_eq_single (i : Fin (56-1))]
  · simp [coeff_C_mul,coeff_X_pow]
  · intro j _ h
    have ne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [coeff_C_mul,coeff_X_pow,ne]
  · simp

theorem head_rows (x : VecN 55) : Centered (rowsPoly x) := by
  have high (n : ℕ) (hn : 55 ≤ n) :
      (rowsPoly x).coeff n = if n = 56 then 1 else 0 := by
    unfold rowsPoly centeredPoly
    rw [coeff_add,finsetSum_coeff,coeff_X_pow,Finset.sum_eq_zero,add_zero]
    intro i _
    have ne : n ≠ i.val := by omega
    simp [coeff_C_mul,coeff_X_pow,ne]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_,?_,?_⟩
  · intro n hn
    rw [high n (by omega),ite_eq_right (by omega)]
  · rw [high 56 (by decide),ite_eq_left rfl]
  · rw [high 55 (by decide),ite_eq_right (by decide)]

def lows (z x : VecN 55) : VecN 55 := fun i =>
  if i.val = 52 then z 52 + x 2 else if i.val = 53 then z 53 + x 1
  else if i.val = 54 then z 54 + x 0 else z i

theorem lows_eq (z x : VecN 55) : lows z x = liftLow z (rowsPoly x) := by
  funext i
  simp only [lows,liftLow]
  rw [show (rowsPoly x).coeff 2 = x 2 from low_rows x 2,
    show (rowsPoly x).coeff 1 = x 1 from low_rows x 1,
    show (rowsPoly x).coeff 0 = x 0 from low_rows x 0]

def divide (x : VecN 55) (s : ℝ) : VecN 55 := fun i => x i / s^(56-i.val)

theorem poly_divide (x : VecN 55) {s : ℝ} (hs : s ≠ 0) :
    rowsPoly (divide x s) = normalized (rowsPoly x) s := by
  ext n
  by_cases hl : n < 55
  · have ha := low_rows x ⟨n,hl⟩
    have hb := low_rows (divide x s) ⟨n,hl⟩
    exact hb.trans ((normalized_coeff _ hs (by omega : n ≤ 56)).trans
      (congrArg (fun a => a / s^(56-n)) ha)).symm
  obtain ⟨h1,h2,h3⟩ := head_rows (divide x s)
  obtain ⟨g1,g2,g3⟩ := centered_norm (head_rows x) hs
  by_cases hn : n = 55
  · rw [hn,h3,g3]
  by_cases he : n = 56
  · rw [he,h2,g2]
  rw [coeff_eq_zero_of_natDegree_lt (h1.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt (g1.trans_lt (by omega))]

abbrev ProgramParams := (VecN 55) × ℝ × ℝ × ℝ

def finalImage (a : ProgramParams) : VecN 55 := fun i =>
  a.2.2.2^(56-i.val) * (adjusted a.1 a.2.1 a.2.2.1).coeff i.val

theorem final_exact {s : ℝ} (hs : s ≠ 0) {z x : VecN 55}
    (he : adjusted z (divide x s 5) (divide x s 4) = rowsPoly (divide x s)) :
    finalImage (z,divide x s 5,divide x s 4,s) = x := by
  funext i
  change s ^ (56-i.val) * (adjusted z (divide x s 5) (divide x s 4)).coeff i.val = _
  rw [he,low_rows]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hs)

theorem row_program {s : ℝ} (hs : s ≠ 0) {z x : VecN 55} (hk : 0 < z 31)
    (he : adjusted z (divide x s 5) (divide x s 4) = rowsPoly (divide x s)) :
    Computes (inputs ℝ) 8 (rowsPoly x) := by
  apply readout_scale hs
  rw [← poly_divide _ hs,← he]
  exact eight_products _ hk _ _

#print axioms low_rows
#print axioms head_rows
#print axioms poly_divide
#print axioms final_exact
#print axioms row_program

end
end Ch6Upper.Plane56
