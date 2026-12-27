module

public import RA18.ComplementIdentity
public import RA18.SparseMinimum
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matching arbitrary data on a selected lower-dimensional span. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Saturated
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {U : Frame r m} {w : ι → ℝ} {I : Finset ι}

omit [Fintype ι] in
theorem range_eq (h : Function.Injective (A * U).mulVec) (ha : A.rank ≤ m)
    (x : Fin r → ℝ) : ∃ y : Fin m → ℝ, A *ᵥ x = A *ᵥ (U *ᵥ y) := by
  have hl : LinearMap.range (A * U).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨y,rfl⟩
    exact ⟨U *ᵥ y,mulVec_mulVec y A U⟩
  have he := Submodule.eq_of_le_of_finrank_le hl (by
    rw [finrank_range_mulVecLin,LinearMap.finrank_range_of_inj h,Module.finrank_pi,
      Fintype.card_fin]
    exact ha)
  have hx : A *ᵥ x ∈ LinearMap.range (A * U).mulVecLin := by
    rw [he]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,by rw [mulVec_mulVec];exact hy.symm⟩

omit [Fintype ι] in
theorem choose (hm : Weighted m) (B : Matrix ι (Fin m) ℝ)
    (hi : Function.Injective (cut B I).mulVec) (hw : ∀ i, 0 < w i)
    (ht : 0 < ∑ i ∈ I, w i) :
    ∃ K ⊆ I, K.card = m ∧ Function.Surjective (cut B K).mulVec ∧
      ∀ x : Fin m → ℝ, (∑ i ∈ I, w i * ((B *ᵥ x) i)^2) ≤
        (∑ i ∈ I, w i) * ∑ i ∈ K, ((B *ᵥ x) i)^2 := by
  classical
  let v (i : I) := w i.val / ∑ i ∈ I, w i
  have hv (i : I) : 0 < v i := div_pos (hw i.val) ht
  have hs : (∑ i : I, v i) ≤ 1 := by
    change (∑ i ∈ I.attach, w i.val / ∑ j ∈ I, w j) ≤ 1
    rw [← sum_div,sum_attach I w,div_self ht.ne']
  obtain ⟨T,hT,h⟩ := hm (cut B I) v hi hv hs
  have inj : Function.Injective (Subtype.val : I → ι) := Subtype.val_injective
  let K := T.image Subtype.val
  have hk : K ⊆ I := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  refine ⟨K,hk,(card_image_of_injective _ inj).trans hT,?_,?_⟩
  · intro b
    obtain ⟨y,hy⟩ := h.interpolate hi hv hT
      (fun j => b ⟨j.val.val,mem_image_of_mem _ j.property⟩)
    refine ⟨y,?_⟩
    funext i
    obtain ⟨j,hj,hji⟩ := mem_image.mp i.property
    obtain ⟨i,hi⟩ := i
    change j.val = i at hji
    subst i
    exact congrFun hy ⟨j,hj⟩
  intro x
  have he (i : I) : v i * ((cut B I *ᵥ x) i)^2 =
      w i.val * ((B *ᵥ x) i.val)^2 / (∑ j ∈ I, w j) := div_mul_eq_mul_div _ _ _
  have h' := h x
  simp_rw [he] at h'
  rw [← sum_div,div_le_iff₀ ht] at h'
  rw [show (∑ i : I, w i.val * ((B *ᵥ x) i.val)^2) =
    ∑ i ∈ I, w i * ((B *ᵥ x) i)^2 from
      sum_attach I (fun i => w i * ((B *ᵥ x) i)^2)] at h'
  dsimp only [K]
  rw [mul_comm,sum_image inj.injOn]
  exact h'

omit [Fintype ι] in
theorem outside (hm : Weighted m) (hi : Function.Injective (cut A I * U).mulVec)
    (ha : (cut A I).rank ≤ m) (hw : ∀ i, 0 < w i) (ht : 0 < ∑ i ∈ I, w i) :
    ∃ K ⊆ I, K.card = m ∧ ∀ x : Fin r → ℝ, (∑ i ∈ I, w i * ((A *ᵥ x) i)^2) ≤
        (∑ i ∈ I, w i) * ∑ i ∈ K, ((A *ᵥ x) i)^2 := by
  have hf : Function.Injective (cut (A*U) I).mulVec := hi
  obtain ⟨K,hK,hc,_,hb⟩ := choose hm (A*U) hf hw ht
  refine ⟨K,hK,hc,fun x => ?_⟩
  obtain ⟨y,hy⟩ := range_eq hi ha x
  have hz (i : ι) (h : i ∈ I) : (A *ᵥ x) i = ((A*U) *ᵥ y) i := by
    rw [← mulVec_mulVec]
    exact congrFun hy ⟨i,h⟩
  rw [sum_congr (s₂ := I) rfl (fun i h => congrArg (fun z : ℝ => w i*z^2) (hz i h)),
    sum_congr (s₂ := K) rfl (fun i h => congrArg (fun z : ℝ => z^2) (hz i (hK h)))]
  exact hb y

end RA18.Weight.Saturated
