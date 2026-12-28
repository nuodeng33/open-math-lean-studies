import TranslateOpen24Center
import StructureCompetition.PrefixFamilies.Moved

/-! An open set of actual, unnormalized targets in the translation
orbit of each individual four-product prefix. -/
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection Set
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem translate24_physical_open {Θ : Set Parameters} (θ : Parameters) (hθ : θ ∈ Θ) :
    (interior (movedImage Θ {1} 2 24)).Nonempty := by
  obtain ⟨Y,W₀,my,dy,h₀,eval₀⟩ := open_arm_center θ
  obtain ⟨x₀,eq₀⟩ := ordinary_point dy my
  obtain ⟨W,cW,hW⟩ := continuous_root (s:=12) (by decide) (normalized_continuous 24)
    (fun x => (normalized_spec x (by decide)).1)
    (fun x => (normalized_spec x (by decide)).2)
  have w₀ : W x₀=W₀ := (hW x₀).unique (eq₀.symm ▸ h₀)
  let H (p : domain 24 × ℝ) := H24 (normalizedTarget p.1) (W p.1) p.2
  have cH : RowContinuous H := by
    intro i
    simp only [H,H24,coeff_add,coeff_C_mul]
    exact ((cW i).comp continuous_fst).add
      (continuous_snd.mul (((cW.square.sub (normalized_continuous 24)) i).comp continuous_fst))
  have eval (t : ℝ) : armZ (H (x₀,t)) = 0 ∧
      armY (H (x₀,t)) = (1+6*depressedA θ)/4 ∧
      armL (H (x₀,t)) = depressedB θ ∧ lowerRemainder (H (x₀,t)) = C (t-1)*X^3 := by
    simp only [H,eq₀,w₀]
    exact eval₀ t
  obtain ⟨cz,cy,cl,ce⟩ := open_arm_rows cH
  let B := fun p => 10*armZ (H p)
  let C₁ := fun p => 4*armY (H p)-6*depressedA θ
  let D := fun p => armL (H p)-depressedA θ*armZ (H p)-depressedB θ
  let a := fun p => 10*(lowerRemainder (H p)).coeff 5
  let b := fun p => 4*(lowerRemainder (H p)).coeff 4
  let c := fun p => (lowerRemainder (H p)).coeff 3 -
      depressedA θ*(lowerRemainder (H p)).coeff 5
  have m (t : ℝ) (_ : t ∈ Icc (1/2:ℝ) 2) : B (x₀,t)^2/40 < C₁ (x₀,t) := by
    unfold B C₁
    rw [(eval t).1,(eval t).2.1]
    linarith
  have zero (t : ℝ) (_ : t ∈ Icc (1/2:ℝ) 2) : D (x₀,t) = 0 := by
    simp [D,(eval t).2.2.1,(eval t).1]
  have r (t : ℝ) : c (x₀,t) = t-1 := by
    simp only [c,(eval t).2.2.2,coeff_C_mul,coeff_X_pow]
    norm_num
  obtain ⟨U,op,mem,sol⟩ := local_crossing x₀ (1/2) 2 (by norm_num)
    B C₁ D a b c (continuous_const.mul cz)
    ((continuous_const.mul cy).sub continuous_const)
    ((cl.sub (continuous_const.mul cz)).sub continuous_const)
    (continuous_const.mul (ce 5)) (continuous_const.mul (ce 4))
    ((ce 3).sub (continuous_const.mul (ce 5))) m zero
    (by rw [r];norm_num) (by rw [r];norm_num)
  have inside : Subtype.val '' U ⊆ movedImage Θ {1} 2 24 := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht,q,hf,hg⟩ := sol x hx
    obtain ⟨my',dy'⟩ := normalized_spec x (by decide)
    obtain ⟨mh,dh⟩ := H24_head (hW x) t
    have prog := realize24 (hW x) dy' my' (transformed θ 1 q) t
      (lt_of_lt_of_le (by norm_num) ht.1)
      ((affine_F θ (H (x,t)) q).trans hf) ((affine_G θ (H (x,t)) dh mh q).trans hg)
    obtain ⟨V,hV,hp⟩ := runs_transformed_forward (a:=1) (q:=q) one_ne_zero prog
    let P := C (leading x)*normalizedTarget x
    have dP : P.natDegree = 24 := (natDegree_C_mul (lead_ne x)).trans dy'
    have nz : P ≠ 0 := by intro z;rw [z,natDegree_zero] at dP;omega
    refine ⟨P,dP,nz,⟨1,rfl,one_ne_zero,q+1*θ.u/4,θ,hθ,V,hV,?_⟩,recover_target x⟩
    rw [show P = C (leading x)*normalizedTarget x from rfl,mul_comp,C_comp]
    exact mul_C_mem (leading x) hp
  exact ((show U.Nonempty from ⟨x₀,mem⟩).image Subtype.val).mono
    (interior_maximal inside ((domain_open 24).isOpenMap_subtypeVal _ op))

#print axioms translate24_physical_open
end
end StructureCompetition.PrefixFamilies
