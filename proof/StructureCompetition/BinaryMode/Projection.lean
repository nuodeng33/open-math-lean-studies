module

public import StructureCompetition.BinaryMode.Global

/-! Nearest rank-one tensors are precisely the projections at contact products. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T Z : Tensor m n} {u : Vec 2} {v : Vec n}

theorem domain_inner_smul (x y : Domain n) (r : ℝ) :
    ⟪r • x,y⟫ = r*⟪x,y⟫ := real_inner_smul_left x y r

theorem domain_inner_sq (z : Domain n) : ⟪z,z⟫=‖z‖^2 :=
  real_inner_self_eq_norm_sq z

def pure (u : Vec 2) (v : Vec n) (w : Vec m) : Tensor m n :=
  (innerSL ℝ (u ⊗ₜ[ℝ] v)).smulRight w

theorem pure_apply (u : Vec 2) (v : Vec n) (w : Vec m) (z : Domain n) :
    pure u v w z=⟪u ⊗ₜ[ℝ] v,z⟫ • w := rfl

def RankOneCone (Z : Tensor m n) : Prop :=
  ∃ u v w, Z = pure u v w

def projection (T : Tensor m n) (u : Vec 2) (v : Vec n) : Tensor m n :=
  pure u v (T (u ⊗ₜ[ℝ] v))

def Nearest (T Z : Tensor m n) : Prop :=
  RankOneCone Z ∧ ∀ W : Tensor m n, RankOneCone W → frobenius (T-Z) ≤ frobenius (T-W)

theorem rankOne_unit (hn : 0<n) (h : RankOneCone Z) :
    ∃ u v w, ‖u‖=1 ∧ ‖v‖=1 ∧ Z=pure u v w := by
  obtain ⟨x,y,z,rfl⟩ := h
  by_cases hx : x=0
  · refine ⟨standard 2 0,standard n ⟨0,hn⟩,0,
      (standard 2).orthonormal.1 _,(standard n).orthonormal.1 _,?_⟩
    apply ContinuousLinearMap.ext
    intro t
    simp [hx,pure_apply]
  by_cases hy : y=0
  · refine ⟨standard 2 0,standard n ⟨0,hn⟩,0,
      (standard 2).orthonormal.1 _,(standard n).orthonormal.1 _,?_⟩
    apply ContinuousLinearMap.ext
    intro t
    simp [hy,pure_apply]
  refine ⟨‖x‖⁻¹ • x,‖y‖⁻¹ • y,(‖x‖*‖y‖) • z,normalized hx,normalized hy,?_⟩
  apply ContinuousLinearMap.ext
  intro t
  rw [pure_apply,pure_apply,←smul_tmul',tmul_smul,domain_inner_smul,
    domain_inner_smul,smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hx,norm_ne_zero_iff.mpr hy]

theorem projection_identity (hn : 0<n) (T : Tensor m n)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (w : Vec m) :
    energy (T-pure u v w) = energy T - ‖T (u ⊗ₜ[ℝ] v)‖^2 +
      ‖T (u ⊗ₜ[ℝ] v)-w‖^2 := by
  let i : Fin (2*n) := ⟨0,by omega⟩
  let z := u ⊗ₜ[ℝ] v
  have hz : ‖z‖=1 := by simp [z,hu,hv]
  obtain ⟨b,hb⟩ := basis_at (finrank_domain n) i hz
  have ht (j : Fin (2*n)) (hj : j≠i) : (T-pure u v w) (b j)=T (b j) := by
    have hx : ⟪u ⊗ₜ[ℝ] v,b j⟫=0 := by
      change ⟪z,b j⟫=0
      rw [←hb]
      exact b.orthonormal.2 (Ne.symm hj)
    change T (b j) - ⟪u ⊗ₜ[ℝ] v,b j⟫ • w = _
    rw [hx,zero_smul,sub_zero]
  have hi : (T-pure u v w) (b i)=T z-w := by
    rw [hb]
    change T z - ⟪z,z⟫ • w = _
    rw [domain_inner_sq,hz,one_pow,one_smul]
  have he : energy (T-pure u v w) - energy T = ‖T z-w‖^2-‖T z‖^2 := by
    rw [energy_basis _ b,energy_basis T b,← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · rw [hi,hb]
    · intro j _ hj
      rw [ht j hj,sub_self]
    · exact fun h => (h (Finset.mem_univ _)).elim
  unfold z at he
  linarith only [he]

theorem cone_lower (hn : 0<n) (T : Tensor m n) (h : RankOneCone Z) :
    energy T - (spectral T)^2 ≤ energy (T-Z) := by
  obtain ⟨_,_,w,hu,hv,rfl⟩ := rankOne_unit hn h
  rw [projection_identity hn T hu hv w]
  exact le_add_of_le_of_nonneg
    (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (test_le T hu hv) 2) _) (sq_nonneg _)

theorem contact_distance (hn : 0<n) (hc : Contact T u v) :
    energy (T-projection T u v) = energy T - (spectral T)^2 := by
  rw [projection,projection_identity hn T hc.1 hc.2.1,sub_self,norm_zero,hc.2.2]
  ring

theorem nearest_iff_energy (hn : 0<n) (h : RankOneCone Z) :
    Nearest T Z ↔ energy (T-Z)=energy T-(spectral T)^2 := by
  constructor
  · intro hnz
    obtain ⟨x,y,hxy⟩ := exists_contact hn T
    have le := hnz.2 (projection T x y) ⟨x,y,_,rfl⟩
    have hs := pow_le_pow_left₀ (show 0≤frobenius (T-Z) from Real.sqrt_nonneg _) le 2
    rw [frobenius_sq,frobenius_sq,contact_distance hn hxy] at hs
    exact le_antisymm hs (cone_lower hn T h)
  intro eq
  refine ⟨h,fun W hw => Real.sqrt_le_sqrt ?_⟩
  rw [eq]
  exact cone_lower hn T hw

theorem nearest_projection (hn : 0<n) (hc : Contact T u v) :
    Nearest T (projection T u v) :=
  (nearest_iff_energy hn ⟨u,v,_,rfl⟩).mpr (contact_distance hn hc)

theorem nearest_iff_contact (hn : 0<n) :
    Nearest T Z ↔ ∃ x y, Contact T x y ∧ Z=projection T x y := by
  constructor
  · intro h
    have eq := (nearest_iff_energy hn h.1).mp h
    obtain ⟨x,y,w,hx,hy,rfl⟩ := rankOne_unit hn h.1
    rw [projection_identity hn T hx hy w] at eq
    have hle := deficit_nonneg T hx hy
    have he : ‖T (x ⊗ₜ[ℝ] y)-w‖^2=0 := by linarith only [eq,hle,sq_nonneg (‖T (x ⊗ₜ[ℝ] y)-w‖)]
    have ht := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
    have hnorm := (sq_eq_sq₀ (norm_nonneg _) (spectral_nonneg hn T)).mp
      (show ‖T (x ⊗ₜ[ℝ] y)‖^2=(spectral T)^2 from by linarith only [eq,he])
    exact ⟨x,y,⟨hx,hy,hnorm⟩,by rw [projection,ht]⟩
  rintro ⟨x,y,h,rfl⟩
  exact nearest_projection hn h

end
end StructureCompetition.BinaryMode
