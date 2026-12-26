module

public import RankCompetition.NR01.ShadowUniqueWeight

/-!
# Simplicity at a uniquely exposed point
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

variable {x y : I → ℝ}


variable {u : I → ℝ} {V : Submodule ℝ (I → ℝ)} {m : (I → ℝ) →ₗ[ℝ] ℝ}

theorem cone_bound (hb : b ∈ V) (hp : ∀ i, 0 < b i) (hm : m b = 1)
    (hw : NoRay (V ⊓ m.ker)) (f : (I → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ v : Points (V ⊓ m.ker) b, 0 ≤ f v.val)
    {y : I → ℝ} (hy : y ∈ V) (hy' : ∀ i, 0 ≤ y i) : 0 ≤ f y := by
  rcases lt_or_ge 0 (m y) with hm'|hm'
  · let z := (m y)⁻¹ • y
    have hz : Feasible (V ⊓ m.ker) b z := by
      refine ⟨⟨V.sub_mem (V.smul_mem _ hy) hb,LinearMap.mem_ker.mpr ?_⟩,?_⟩
      · simp [z,hm,hm'.ne']
      exact fun i => mul_nonneg (inv_pos.mpr hm').le (hy' i)
    obtain ⟨v,_,hle⟩ := vertex_min hw hz f
    have hf := (h v).trans hle
    unfold z at hf
    rw [map_smul,smul_eq_mul] at hf
    exact nonneg_of_mul_nonneg_right hf (inv_pos.mpr hm')
  have hzero : y - m y • b = 0 := by
    refine hw _ ⟨V.sub_mem hy (V.smul_mem _ hb),LinearMap.mem_ker.mpr (by simp [hm])⟩ ?_
    intro i
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hm' (hp i).le).trans (hy' i))
  have he : y = 0 := by
    funext i
    rw [Pi.zero_apply]
    refine le_antisymm ?_ (hy' i)
    rw [congrFun (sub_eq_zero.mp hzero) i]
    exact mul_nonpos_of_nonpos_of_nonneg hm' (hp i).le
  rw [he,map_zero]

theorem weight_nn (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 ≤ x i) : 0 ≤ weight u x := by
  rw [weight_apply]
  exact sum_nonneg fun i _ => mul_nonneg (hu i) (hx i)

theorem weight_face (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 ≤ x i)
    (h : weight u x = 0) (he : active x ⊆ active y) : weight u y = 0 := by
  rw [weight_apply] at h ⊢
  apply sum_eq_zero
  intro i hi
  have ht := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hu j) (hx j))).mp h i hi
  rcases mul_eq_zero.mp ht with h|h
  · rw [h,zero_mul]
  rw [mem_active.mp (he (mem_active.mpr h)),mul_zero]

theorem UniqueWeight.basis (hun : UniqueWeight V u) (hb : b ∈ V) (hp : ∀ i, 0 < b i)
    (hm : m b = 1) (hw : NoRay (V ⊓ m.ker)) (hu : ∀ i, 0 ≤ u i)
    (hx : Feasible (V ⊓ m.ker) b x) (hz : weight u x = 0)
    (he : ∀ v : Points (V ⊓ m.ker) b, weight u v.val = 0 → v.val = x) :
    Vertex (V ⊓ m.ker) b x ∧ BasisSet (V ⊓ m.ker) (active x) := by
  have hv : Vertex (V ⊓ m.ker) b x := by
    obtain ⟨v,hs⟩ := vertex_above hx
    rw [← he v (weight_face hu hx.2 hz hs)]
    exact v.property
  have mem : x ∈ V := (V.sub_mem_iff_left hb).mp hx.1.1
  have mass : m x = 1 := by
    have hm' := LinearMap.mem_ker.mp hx.1.2
    rw [map_sub,hm,sub_eq_zero] at hm'
    exact hm'
  refine ⟨hv,hv.2.inj,hun.surj hu mem m mass ?_⟩
  intro k hk
  obtain ⟨δ,hd,hδ⟩ := positive_step (x := fun v : Points (V ⊓ m.ker) b => weight u v.val)
    (y := fun v => -v.val k) (fun v => weight_nn hu v.property.1.2)
    (fun v h => by rw [he v h,mem_active.mp hk,neg_zero])
  apply hun.strict hb hp hd
  let f := weight u - δ • (LinearMap.proj k : (I → ℝ) →ₗ[ℝ] ℝ)
  have h (v : Points (V ⊓ m.ker) b) : 0 ≤ f v.val := by
    change 0 ≤ weight u v.val - δ * v.val k
    simpa [sub_eq_add_neg] using hδ v
  intro y hy hnn
  exact sub_nonneg.mp (cone_bound hb hp hm hw f h hy hnn)

end RankCompetition.NR01.Odd.Slice
