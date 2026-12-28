module

public import StructureCompetition.BinaryMode.Core

/-! Deficits on a product orthonormal basis, with equality on every unit product. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n} {u : Vec 2} {v : Vec n}

theorem normalized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (h : x≠0) :
    ‖‖x‖⁻¹ • x‖=1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem product_norm_formula (T : Tensor m n) {u : Vec 2} {v : Vec n} (hu : u≠0) (hv : v≠0) :
    ‖T (u ⊗ₜ[ℝ] v)‖ = ‖u‖*‖v‖*‖T ((‖u‖⁻¹ • u) ⊗ₜ[ℝ] (‖v‖⁻¹ • v))‖ := by
  let z := (‖u‖⁻¹ • u) ⊗ₜ[ℝ] (‖v‖⁻¹ • v)
  have he : (‖u‖*‖v‖) • z = u ⊗ₜ[ℝ] v := by
    unfold z
    rw [mul_smul,←tmul_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hv),
      smul_tmul',smul_inv_smul₀ (norm_ne_zero_iff.mpr hu)]
  rw [←he,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖u‖*‖v‖)]

theorem norm_on_product (T : Tensor m n) (u : Vec 2) (v : Vec n) :
    ‖T (u ⊗ₜ[ℝ] v)‖ ≤ ‖u‖*‖v‖*spectral T := by
  by_cases hu : u=0
  · simp [hu]
  by_cases hv : v=0
  · simp [hv]
  rw [product_norm_formula T hu hv]
  exact mul_le_mul_of_nonneg_left (test_le T (normalized hu) (normalized hv)) (by positivity)

theorem energy_products (T : Tensor m n) (a : OrthonormalBasis (Fin 2) ℝ (Vec 2))
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) :
    energy T = ∑ i : Fin 2 × Fin n, ‖T (a i.1 ⊗ₜ[ℝ] b i.2)‖^2 := by
  rw [energy_basis _ (a.tensorProduct b)]
  simp only [OrthonormalBasis.tensorProduct_apply']

theorem energy_deficit (T : Tensor m n) (a : OrthonormalBasis (Fin 2) ℝ (Vec 2))
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) :
    2*(n:ℝ)*(spectral T)^2-energy T =
      ∑ i : Fin 2 × Fin n, ((spectral T)^2 - ‖T (a i.1 ⊗ₜ[ℝ] b i.2)‖^2) := by
  rw [Finset.sum_sub_distrib,energy_products T a b]
  simp

theorem deficit_nonneg (T : Tensor m n) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    0 ≤ (spectral T)^2 - ‖T (u ⊗ₜ[ℝ] v)‖^2 :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (test_le T hu hv) 2)

lemma indexed_deficit (T : Tensor m n) (a : OrthonormalBasis (Fin 2) ℝ (Vec 2))
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (i : Fin 2 × Fin n) :
    (spectral T)^2 - ‖T (a i.1 ⊗ₜ[ℝ] b i.2)‖^2 ≤ 2*(n:ℝ)*(spectral T)^2-energy T := by
  rw [energy_deficit T a b]
  let g := fun j : Fin 2 × Fin n => (spectral T)^2 - ‖T (a j.1 ⊗ₜ[ℝ] b j.2)‖^2
  have hg : ∀ j ∈ Finset.univ, 0 ≤ g j := fun j _ =>
    deficit_nonneg T (a.orthonormal.1 j.1) (b.orthonormal.1 j.2)
  exact Finset.single_le_sum hg (Finset.mem_univ i)

/-- Each individual deficit costs at most the entire energy shortfall. -/
theorem product_deficit (hn : 0<n) (T : Tensor m n) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (spectral T)^2 - ‖T (u ⊗ₜ[ℝ] v)‖^2 ≤ 2*(n:ℝ)*(spectral T)^2-energy T := by
  let k : Fin n := ⟨0,hn⟩
  obtain ⟨a,ha⟩ := basis_at (finrank_vec 2) 0 hu
  obtain ⟨b,hb⟩ := basis_at (finrank_vec n) k hv
  have h := indexed_deficit T a b (0,k)
  change (spectral T)^2 - ‖T (a 0 ⊗ₜ[ℝ] b k)‖^2 ≤ _ at h
  rwa [ha,hb] at h

theorem energy_le (T : Tensor m n) : energy T ≤ 2*(n:ℝ)*(spectral T)^2 := by
  apply sub_nonneg.mp
  rw [energy_deficit T (standard 2) (standard n)]
  exact Finset.sum_nonneg (fun _ _ => deficit_nonneg T
    ((standard 2).orthonormal.1 _) ((standard n).orthonormal.1 _))

theorem spectral_pos (hn : 0<n) (h : T≠0) : 0<spectral T := by
  apply lt_of_le_of_ne (spectral_nonneg hn T)
  intro he
  have hb := energy_le T
  rw [←he,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hb
  exact h ((energy_zero_iff T).mp (le_antisymm hb (energy_nonneg T)))

theorem energy_eq_iff (hn : 0<n) (T : Tensor m n) :
    energy T = 2*(n:ℝ)*(spectral T)^2 ↔
      ∀ u v, ‖T (u ⊗ₜ[ℝ] v)‖ = ‖u‖*‖v‖*spectral T := by
  constructor
  · intro he
    have unit {x : Vec 2} {y : Vec n} (hx : ‖x‖=1) (hy : ‖y‖=1) :
        ‖T (x ⊗ₜ[ℝ] y)‖=spectral T := by
      apply (sq_eq_sq₀ (norm_nonneg _) (spectral_nonneg hn T)).mp
      have h := product_deficit hn T hx hy
      rw [he,sub_self] at h
      exact (sub_eq_zero.mp (le_antisymm h (deficit_nonneg T hx hy))).symm
    intro x y
    by_cases hx : x=0
    · simp [hx]
    by_cases hy : y=0
    · simp [hy]
    rw [product_norm_formula T hx hy, unit (normalized hx) (normalized hy)]
  intro hall
  apply sub_eq_zero.mp
  rw [energy_products T (standard 2) (standard n)]
  simp only [hall,OrthonormalBasis.norm_eq_one,one_mul]
  simp

theorem orthogonal_iff (hn : 0<n) (h : spectral T=1) :
    energy T=2*(n:ℝ) ↔ OrthogonalMultiplication T := by
  simpa only [h,one_pow,mul_one,OrthogonalMultiplication] using energy_eq_iff hn T

theorem orthogonal_spectral (hn : 0<n) (ht : OrthogonalMultiplication T) :
    spectral T=1 := by
  obtain ⟨u,v,h₁,h₂,h₃⟩ := exists_contact hn T
  rw [←h₃,ht,h₁,h₂,mul_one]

end
end StructureCompetition.BinaryMode
