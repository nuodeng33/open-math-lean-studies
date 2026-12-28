module

public import StructureCompetition.BinaryMode.Saturation
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A singular binary direction forces a missing unit of energy in odd square size. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n m : ℕ}

def pencil (T : Tensor m n) : Vec 2 →L[ℝ] Vec n →L[ℝ] Vec m :=
  ((ContinuousLinearMap.compL ℝ (Vec n) (Domain n) (Vec m)) T).comp
    (TensorProduct.mkL ℝ (Vec 2) (Vec n))

@[simp] theorem pencil_apply (T : Tensor m n) (u : Vec 2) (v : Vec n) :
    pencil T u v = T (u ⊗ₜ[ℝ] v) := rfl

theorem odd_det (ho : Odd n) (T : Tensor n n) (u : Vec 2) :
    (pencil T (-u)).det = -(pencil T u).det := by
  rw [←neg_one_smul ℝ u,map_smul]
  change LinearMap.det ((-1:ℝ) • (pencil T u).toLinearMap) = -LinearMap.det (pencil T u).toLinearMap
  rw [LinearMap.det_smul,finrank_vec,ho.neg_one_pow,neg_one_mul]

theorem singular_direction (ho : Odd n) (T : Tensor n n) :
    ∃ u : Vec 2, ‖u‖=1 ∧ (pencil T u).det=0 := by
  let D := fun u => (pencil T u).det
  have hd : Continuous D := ContinuousLinearMap.continuous_det.comp (pencil T).continuous
  let e := standard 2 0
  have he : ‖e‖=1 := (standard 2).orthonormal.1 0
  have hp : 1 < Module.rank ℝ (Vec 2) := by
    rw [←finrank_eq_rank,finrank_vec]
    norm_num
  have hconn := isPreconnected_sphere hp (0:Vec 2) 1
  have h₁ : e ∈ Metric.sphere (0:Vec 2) 1 := by simpa using he
  have h₂ : -e ∈ Metric.sphere (0:Vec 2) 1 := by simpa using he
  have hn : D (-e) = -D e := odd_det ho T e
  have hz : (0:ℝ)∈D '' Metric.sphere 0 1 := by
    rcases le_total 0 (D e) with pos|neg
    · exact hconn.intermediate_value h₂ h₁ hd.continuousOn ⟨by linarith,pos⟩
    exact hconn.intermediate_value h₁ h₂ hd.continuousOn ⟨neg,by linarith⟩
  obtain ⟨u,hu,det⟩ := hz
  exact ⟨u,by simpa using hu,det⟩

theorem zero_product (ho : Odd n) (T : Tensor n n) :
    ∃ (u : Vec 2) (v : Vec n), ‖u‖=1 ∧ ‖v‖=1 ∧ T (u ⊗ₜ[ℝ] v)=0 := by
  obtain ⟨u,hu,det⟩ := singular_direction ho T
  let A := (pencil T u).toLinearMap
  have hker : LinearMap.ker A ≠ ⊥ := by
    intro hb
    have hn : IsUnit (LinearMap.det A) :=
      (LinearEquiv.ofInjectiveEndo A (LinearMap.ker_eq_bot.mp hb)).isUnit_det'
    exact hn.ne_zero det
  obtain ⟨v,hv,ne⟩ := (LinearMap.ker A).ne_bot_iff.mp hker
  change T (u ⊗ₜ[ℝ] v)=0 at hv
  exact ⟨u,‖v‖⁻¹ • v,hu,normalized ne,by rw [tmul_smul,map_smul,hv,smul_zero]⟩

theorem odd_energy_le (ho : Odd n) (T : Tensor n n) :
    energy T ≤ (2*(n:ℝ)-1)*(spectral T)^2 := by
  obtain ⟨u,v,hu,hv,hz⟩ := zero_product ho T
  have h := product_deficit ho.pos T hu hv
  rw [hz,norm_zero] at h
  linarith

def capacity (m n : ℕ) : ℝ :=
  if m=n ∧ Odd n then 2*(n:ℝ)-1 else 2*(n:ℝ)

theorem capacity_pos (hn : 0<n) : 0<capacity m n := by
  have h : 1≤(n:ℝ) := by exact_mod_cast hn
  unfold capacity
  split <;> linarith

theorem energy_capacity (T : Tensor m n) :
    energy T ≤ capacity m n * (spectral T)^2 := by
  unfold capacity
  split
  next h =>
    obtain ⟨rfl,ho⟩ := h
    exact odd_energy_le ho T
  exact energy_le T

theorem ratio_sq (T : Tensor m n) : (ratio T)^2=(spectral T)^2/energy T := by
  rw [ratio,div_pow,frobenius_sq]

theorem lower_bound (hn : 0<n) {T : Tensor m n} (ht : T≠0) :
    1 / capacity m n ≤ (ratio T)^2 := by
  have he : 0<energy T := lt_of_le_of_ne (energy_nonneg _) (Ne.symm ((energy_zero_iff _).not.mpr ht))
  rw [ratio_sq,div_le_div_iff₀ (capacity_pos hn) he,one_mul,mul_comm]
  exact energy_capacity T

end
end StructureCompetition.BinaryMode
