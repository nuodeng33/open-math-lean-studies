import DropUnion.TaylorSphereLimits
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Chapter 4 §4.7. The sphere is the unit sphere in the twenty-five
free rows of the actual drop hyperplane. -/
namespace MultiplicationBudget.DropUnion.DegreeDrop
open Set
noncomputable section

abbrev Directions := EuclideanSpace ℝ (Fin 25)
abbrev Unit24 := Metric.sphere (0 : Directions) 1
abbrev Projective24 := Projectivization ℝ Directions

def index (i : Fin 25) : Fin 33 := ⟨i.val+7,by omega⟩

lemma index_injective : Function.Injective index := by
  intro i j h
  apply Fin.ext
  have he : i.val+7 = j.val+7 := congrArg Fin.val h
  omega

def trim (P : E32) : Directions :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 25 => ℝ)).symm (fun i => P (index i))

def pad (v : Directions) : E32 := fun k =>
  if good : 7 ≤ k.val ∧ k.val < 32 then v ⟨k.val-7,by omega⟩ else 0

theorem trim_continuous : Continuous trim := by
  apply (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp
  exact continuous_pi fun i => continuous_apply (index i)

theorem pad_continuous : Continuous pad := by
  apply continuous_pi
  intro k
  by_cases h : 7 ≤ k.val ∧ k.val < 32
  · simp only [pad,dite_eq_left h]
    fun_prop
  simp only [pad,dite_eq_right h]
  exact continuous_const

lemma pad_index (v : Directions) (i : Fin 25) : pad v (index i) = v i := by
  have h : 7 ≤ (index i).val ∧ (index i).val < 32 := by simp [index];omega
  rw [pad,dite_eq_left h]
  apply congrArg (fun j : Fin 25 => v j)
  apply Fin.ext
  simp [index]

lemma trim_pad (v : Directions) : trim (pad v) = v := by
  ext i
  exact pad_index v i

lemma pad_trim {P : E32} (hp : P ∈ DropSphere24) : pad (trim P) = P := by
  funext k
  by_cases h : 7 ≤ k.val ∧ k.val < 32
  · rw [pad,dite_eq_left h]
    change P (index ⟨k.val-7,by omega⟩) = P k
    congr 1
    apply Fin.ext
    simp only [index]
    omega
  rw [pad,dite_eq_right h]
  by_cases hk : k.val ≤ 6
  · exact (hp.1 k hk).symm
  have he : k = Fin.last 32 := by apply Fin.ext;simp;omega
  rw [he]
  exact hp.2.1.symm

lemma trim_scale (t : ℝ) (P : E32) : trim (t • P) = t • trim P := by
  ext i
  rfl

lemma pad_scale (t : ℝ) (v : Directions) : pad (t • v) = t • pad v := by
  funext i
  by_cases h : 7 ≤ i.val ∧ i.val < 32
  · rw [Pi.smul_apply,pad,dite_eq_left h,pad,dite_eq_left h]
    rfl
  simp [pad,h]

theorem pad_norm (v : Directions) : normSq33 (pad v) = ‖v‖^2 := by
  unfold normSq33 dot33
  have he : ∑ i : Fin 33, pad v i * pad v i =
      ∑ i ∈ Finset.univ.image index, pad v i * pad v i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ h
    have hi : ¬ (7 ≤ i.val ∧ i.val < 32) := by
      intro hi
      apply h
      refine Finset.mem_image.mpr ⟨⟨i.val-7,by omega⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext
      simp only [index]
      omega
    simp [pad,hi]
  rw [he,Finset.sum_image index_injective.injOn,EuclideanSpace.real_norm_sq_eq]
  simp only [pad_index,sq]

theorem sphere_iff (v : Directions) : pad v ∈ DropSphere24 ↔ v ∈ Unit24 := by
  rw [Metric.mem_sphere,dist_zero_right]
  constructor
  · intro h
    have he := h.2.2
    rw [pad_norm] at he
    nlinarith only [he,norm_nonneg v]
  intro h
  refine ⟨?_,?_,by rw [pad_norm,h,one_pow]⟩
  · intro k hk
    exact dite_eq_right (by omega)
  exact dite_eq_right (by simp)

def sphereHomeo : Unit24 ≃ₜ DropSphere24 where
  toFun v := ⟨pad v.val,(sphere_iff v.val).mpr v.property⟩
  invFun P := ⟨trim P.val,(sphere_iff _).mp (by rw [pad_trim P.property]; exact P.property)⟩
  left_inv v := Subtype.ext (trim_pad v.val)
  right_inv P := Subtype.ext (pad_trim P.property)
  continuous_toFun := (pad_continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (trim_continuous.comp continuous_subtypeVal).subtype_mk _

theorem sphere_compact : CompactSpace DropSphere24 :=
  sphereHomeo.surjective.compactSpace sphereHomeo.continuous

lemma trim_unit (P : DropSphere24) : ‖trim P.val‖ = 1 := by
  have h : trim P.val ∈ Unit24 := (sphereHomeo.symm P).property
  rwa [Metric.mem_sphere, dist_zero_right] at h

lemma trim_ne (P : DropSphere24) : trim P.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [trim_unit];exact one_ne_zero)

def line (P : DropSphere24) : Projective24 :=
  Projectivization.mk ℝ (trim P.val) (trim_ne P)

theorem line_continuous : Continuous line :=
  Projectivization.continuous_mk (trim_continuous.comp continuous_subtypeVal) trim_ne

abbrev Punctured := {v : Directions // v ≠ 0}

def normalize (v : Punctured) : DropSphere24 :=
  sphereHomeo ⟨‖v.val‖⁻¹ • v.val,by
    have h := norm_pos_iff.mpr v.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']⟩

theorem normalize_continuous : Continuous normalize := by
  have hv : Continuous (fun v : Punctured => v.val) := continuous_subtypeVal
  exact sphereHomeo.continuous.comp ((hv.norm.inv₀ fun v => norm_ne_zero_iff.mpr v.property).smul hv
    |>.subtype_mk _)

theorem line_normalize (v : Punctured) : line (normalize v) = Projectivization.mk' ℝ v := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨‖v.val‖⁻¹,(trim_pad _).symm⟩

theorem line_surjective : Function.Surjective line := by
  intro x
  exact ⟨normalize ⟨x.rep,x.rep_ne_zero⟩,(line_normalize _).trans x.mk_rep⟩

theorem projective_compact : CompactSpace Projective24 := by
  let := sphere_compact
  exact line_surjective.compactSpace line_continuous

#print axioms Directions
#print axioms Unit24
#print axioms Projective24
#print axioms index
#print axioms index_injective
#print axioms trim
#print axioms pad
#print axioms trim_continuous
#print axioms pad_continuous
#print axioms pad_index
#print axioms trim_pad
#print axioms pad_trim
#print axioms trim_scale
#print axioms pad_scale
#print axioms pad_norm
#print axioms sphere_iff
#print axioms sphereHomeo
#print axioms sphere_compact
#print axioms trim_unit
#print axioms trim_ne
#print axioms line
#print axioms line_continuous
#print axioms Punctured
#print axioms normalize
#print axioms normalize_continuous
#print axioms line_normalize
#print axioms line_surjective
#print axioms projective_compact
end
end MultiplicationBudget.DropUnion.DegreeDrop
