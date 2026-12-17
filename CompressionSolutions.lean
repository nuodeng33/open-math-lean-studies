module

public import CompressionImplicit

@[expose] public section

/-! Physical positive solutions correspond to the actual local system:
no coefficient, degree, determinant or reality requirement drops out. -/
open Filter Topology Matrix Polynomial
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

def normalizedCompressionWeight {n : ℕ} (d : Fin (n+1) → ℝ) : Fin n → ℝ :=
  fun i => d i.succ / d 0

def reconstructCompressionWeight {n : ℕ} (x : Fin (n+1) → ℝ) (z : CompressionParam n) :
    Fin (n+1) → ℝ := compressionScale x z • (Fin.cons (1 : ℝ) z.1 : Fin (n+1) → ℝ)

theorem compressionScale_pos {n : ℕ} (x : Fin (n+1) → ℝ) (z : CompressionParam n)
    (hu : ∀ i, 0 < z.1 i) (hc : ∀ i, 0 < compressedNodes x z.2 i) :
    0 < compressionScale x z := by
  unfold compressionScale
  exact Real.rpow_pos_of_pos (div_pos (Finset.prod_pos (fun i _ => hc i))
    (mul_pos (by positivity) (Finset.prod_pos (fun i _ => hu i)))) _

theorem compressionScale_pow {n : ℕ} (x : Fin (n+1) → ℝ) (z : CompressionParam n)
    (hu : ∀ i, 0 < z.1 i) (hc : ∀ i, 0 < compressedNodes x z.2 i) :
    (compressionScale x z)^(n+1) =
      (∏ i, compressedNodes x z.2 i)/((Nat.factorial (n+1) : ℝ) * ∏ i, z.1 i) := by
  unfold compressionScale
  exact Real.rpow_inv_natCast_pow (div_nonneg (Finset.prod_nonneg (fun i _ => (hc i).le))
    (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => (hu i).le)))) (Nat.succ_ne_zero _)

theorem compressionWeight_reconstruction {n : ℕ} (x d : Fin (n+1) → ℝ) (δ : ℝ)
    (hx : Function.Injective x) (hδ : 0 < δ)
    (hd : ∀ i, 0 < d i) (hc : ∀ i, 0 < compressedNodes x δ i)
    (hS : (diagonal d*physicalK (compressedNodes x δ)).charpoly = (X-1)^(n+1)) :
    d = reconstructCompressionWeight x (normalizedCompressionWeight d,δ) := by
  let u := normalizedCompressionWeight d
  have H : d = d 0 • (Fin.cons (1 : ℝ) u : Fin (n+1) → ℝ) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · change d k.succ = d 0 * (d k.succ/d 0)
      field_simp [(hd 0).ne']
  have hS' := physical_spectral_product _ _ (compressed_nodes_injective x hx hδ.ne')
    (fun i => (hc i).ne') hS
  have HP : ∏ i, d i = (d 0)^(n+1)*(∏ i, u i) := by
    conv_lhs => arg 2; ext i; rw [H]
    simp [Finset.prod_mul_distrib,Fin.prod_univ_succ]
  have hU : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => (div_pos (hd _) (hd 0)).ne')
  rw [HP] at hS'
  have hD : (d 0)^(n+1) = (∏ i, compressedNodes x δ i) /
      ((Nat.factorial (n+1) : ℝ) * ∏ i, u i) := by
    rw [div_mul_eq_div_div,eq_div_iff hU]
    exact hS'
  have hpow : (compressionScale x (u,δ))^(n+1) = (d 0)^(n+1) :=
    (compressionScale_pow x (u,δ) (fun i => div_pos (hd _) (hd 0)) hc).trans hD.symm
  have hR : compressionScale x (u,δ) = d 0 := by
    apply_fun (fun r : ℝ => r ^ ((((n+1 : ℕ) : ℝ))⁻¹)) at hpow
    rw [Real.pow_rpow_inv_natCast (compressionScale_pos x (u,δ) (fun i => div_pos (hd _) (hd 0)) hc).le
      (Nat.succ_ne_zero _),Real.pow_rpow_inv_natCast (hd 0).le (Nat.succ_ne_zero _)] at hpow
    exact hpow
  rw [reconstructCompressionWeight,hR]
  exact H

theorem compressed_physical_matrix_scale {n : ℕ} (x : Fin (n+1) → ℝ)
    (z : CompressionParam n) (hδ : z.2 ≠ 0) (hr : compressionScale x z ≠ 0) :
    diagonal (Fin.cons 1 z.1) * compressedK x z.2 =
      (z.2/compressionScale x z) •
        (diagonal (reconstructCompressionWeight x z) * physicalK (compressedNodes x z.2)) := by
  rw [← K_compression_identity x hδ,reconstructCompressionWeight,Matrix.diagonal_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,div_mul_cancel₀ _ hr]

theorem physical_solution_to_compression_system {n : ℕ} (x d : Fin (n+1) → ℝ) (δ : ℝ)
    (hx : Function.Injective x) (hδ : 0 < δ)
    (hd : ∀ i, 0 < d i) (hc : ∀ i, 0 < compressedNodes x δ i)
    (hS : (diagonal d*physicalK (compressedNodes x δ)).charpoly = (X-1)^(n+1)) :
    compressionSystem x (normalizedCompressionWeight d,δ) = 0 := by
  let u := normalizedCompressionWeight d
  have hr : 0 < compressionScale x (u,δ) :=
    compressionScale_pos x (u,δ) (fun i => div_pos (hd _) (hd 0)) hc
  have hR := compressionWeight_reconstruction x d δ hx hδ hd hc hS
  funext j
  unfold compressionSystem
  rw [compressed_physical_matrix_scale _ _ hδ.ne' hr.ne',← hR,plusCoefficient_scale,
    physical_unity_spectrum_coefficients _ hS]
  simp only [Pi.zero_apply]
  ring

theorem plusCoefficient_card_det {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    plusCoefficient A m = A.det := by
  have H : plusCoefficient A m = (-A).charpolyRev.coeff m := by
    unfold plusCoefficient
    have hh : (-A).map (C : ℝ →+* ℝ[X]) = -(A.map C) := by
      ext i k : 1
      simp [Matrix.map_apply]
    rw [Matrix.charpolyRev,hh,smul_neg,sub_neg_eq_add]
    rfl
  rw [H,← Matrix.reverse_charpoly,Polynomial.coeff_reverse,Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin,Polynomial.revAt_le le_rfl,Nat.sub_self,Polynomial.coeff_zero_eq_eval_zero]
  simp [Matrix.eval_charpoly]

theorem compression_system_to_physical_solution {n : ℕ} (x : Fin (n+1) → ℝ)
    (z : CompressionParam n) (hx : Function.Injective x) (hδ : 0 < z.2)
    (hu : ∀ i, 0 < z.1 i) (hc : ∀ i, 0 < compressedNodes x z.2 i)
    (hS : compressionSystem x z = 0) :
    (∀ i, 0 < reconstructCompressionWeight x z i) ∧
      (diagonal (reconstructCompressionWeight x z) * physicalK (compressedNodes x z.2)).charpoly =
        (X-1)^(n+1) := by
  let r := compressionScale x z
  let d := reconstructCompressionWeight x z
  let c := compressedNodes x z.2
  have hr : 0 < r := compressionScale_pos x z hu hc
  have hd (i : Fin (n+1)) : 0 < d i := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [d,reconstructCompressionWeight] using hr
    · change 0 < r * z.1 k
      exact mul_pos hr (hu k)
  refine ⟨hd,?_⟩
  apply physical_unity_spectrum_of_coefficients
  intro j hj
  by_cases h₀ : j = 0
  · subst j
    unfold plusCoefficient
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (det (1+(X : ℝ[X]) • (diagonal d * physicalK c).map Polynomial.C)).eval 0 = _
    rw [eval_det_add_X_smul,Matrix.det_one]
    simp
  · by_cases hM : j = n+1
    · subst j
      have hp : ∏ i, d i = r^(n+1)*(∏ i, z.1 i) := by
        have hh : (∏ i : Fin (n+1), Fin.cons (1 : ℝ) z.1 i) = ∏ i, z.1 i := by
          rw [Fin.prod_univ_succ]
          simp
        simp [d,reconstructCompressionWeight,Finset.prod_mul_distrib,hh,r]
      have hP := compressionScale_pow x z hu hc
      have hU : (∏ i, z.1 i) ≠ 0 :=
        (Finset.prod_pos (fun i _ => hu i)).ne'
      have hC : (∏ i, c i) ≠ 0 :=
        (Finset.prod_pos (fun i _ => hc i)).ne'
      have hN : (Nat.factorial (n+1) : ℝ) ≠ 0 := by positivity
      change plusCoefficient (diagonal d * physicalK c) (n+1) = _
      rw [plusCoefficient_card_det,Matrix.det_mul,Matrix.det_diagonal,hp,hP,
        physicalK_det c (compressed_nodes_injective x hx hδ.ne') (fun i => (hc i).ne')]
      simp only [Nat.choose_self,Nat.cast_one]
      field_simp [hU,hC,hN]
      rfl
    · let i : Fin n := ⟨j-1,by omega⟩
      have he : i.val+1 = j := by dsimp [i]; omega
      have H := congrFun hS i
      change compressionSystem x z i = 0 at H
      rw [compressionSystem,compressed_physical_matrix_scale x z hδ.ne' hr.ne',
        plusCoefficient_scale,he] at H
      have H' := sub_eq_zero.mp H
      rw [mul_comm ((n+1).choose j : ℝ) _] at H'
      exact mul_left_cancel₀ (pow_ne_zero _ (div_ne_zero hδ.ne' hr.ne')) H'

#print axioms IE28.physical_solution_to_compression_system
#print axioms IE28.compression_system_to_physical_solution

end
end IE28
