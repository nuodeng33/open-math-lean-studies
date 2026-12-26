import PrefixProjectorDimension
import PrefixFamilyModel
import DoubleRecover

/-! Orthogonal projectors count register spaces intrinsically. A family
of matrices with the same admissible ranges can always be sent to its
canonical projectors without increasing dimension or losing any output. -/

open Polynomial Set Matrix
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.DropUnion
open MF25.DoubleOrbit.Chart (pack pack_bound coords_pack)
open scoped Matrix.Norms.Elementwise

namespace MF25.PrefixFreedom
noncomputable section
set_option maxHeartbeats 1400000
variable {A : Set CutMat} {P Q : CutMat} {V : Space ℝ} {m r b n : ℕ}

def Projector (P : CutMat) := P.transpose=P ∧ P*P=P

def CanonicalGraph (A : Set CutMat) : Set (CutMat × CutMat) :=
  {z | z.1∈A ∧ Represents z.1 z.2}
def canonical (A : Set CutMat) : Set CutMat :=
  (LinearMap.snd ℝ CutMat CutMat) '' CanonicalGraph A

lemma Projector.uniq (hp : Projector P) (hq : Projector Q)
    (vp : CutRep V P) (vq : CutRep V Q) : P=Q := by
  have same (x : Fin 17 → ℝ) :
      x∈LinearMap.range P.mulVecLin ↔ x∈LinearMap.range Q.mulVecLin := by
    have he := (vp (pack x)).symm.trans (vq (pack x))
    rwa [show coords17 (pack x)=x from coords_pack x,and_iff_right (pack_bound x),
      and_iff_right (pack_bound x)] at he
  have fix {B C : CutMat} (h : Projector B)
      (subset : ∀ x, x∈LinearMap.range C.mulVecLin → x∈LinearMap.range B.mulVecLin) :
      B*C=C := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨w,hw⟩ := subset (C *ᵥ v) ⟨v,rfl⟩
    change B *ᵥ w = C *ᵥ v at hw
    rw [← hw,Matrix.mulVec_mulVec,h.2]
  have eq := congrArg Matrix.transpose (fix hp (fun x => (same x).mpr))
  rwa [transpose_mul,hp.1,hq.1,fix hq (fun x => (same x).mp)] at eq

lemma Represents.projection (h : Represents P Q) : Projector Q := by
  obtain ⟨symm,fix,R,hr⟩ := h
  refine ⟨symm,?_⟩
  calc
    Q*Q = Q*(P*R) := congrArg (Q*·) hr
    _ = Q := by rw [←Matrix.mul_assoc,fix,←hr]

lemma Represents.same_range (h : Represents P Q) : CutRep V P ↔ CutRep V Q := by
  obtain ⟨_,fix,R,hr⟩ := h
  have he : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨P *ᵥ v,by rw [mulVecLin_apply,mulVec_mulVec,fix,mulVecLin_apply]⟩
    rintro ⟨v,rfl⟩
    exact ⟨R *ᵥ v,by rw [mulVecLin_apply,mulVec_mulVec,← hr,mulVecLin_apply]⟩
  unfold CutRep
  rw [he]

lemma canonical_dimension (hA : Semi (fun P => P∈A)) :
    Semi (fun Q => Q∈canonical A) ∧ dimension (canonical A) ≤ dimension A := by
  let E := CutMat × CutMat
  have ht : Semi (fun z : E => z.2.transpose=z.2) :=
    semi_eq (pmap_transpose PMap.snd) PMap.snd
  have hm : Semi (fun z : E => z.2*z.1=z.1) := semi_eq (pmap_matmul PMap.snd PMap.fst) PMap.fst
  have hfac : Semi (fun z : E × CutMat => z.1.2=z.1.1*z.2) :=
    semi_eq (PMap.snd.comp PMap.fst) (pmap_matmul (PMap.fst.comp PMap.fst) PMap.snd)
  have g : Semi (fun z => z∈CanonicalGraph A) :=
    (hA.preimage PMap.fst).and (ht.and (hm.and hfac.exists_vector))
  have h₁ : Prod.fst '' CanonicalGraph A ⊆ A := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.1
  have h₂ : ∀ P, {Q | (P,Q)∈CanonicalGraph A}.Subsingleton := by
    intro P Q hq R hr
    exact represents_unique hq.2 hr.2
  exact ⟨semi_image g (PMap.linear (LinearMap.snd ℝ CutMat CutMat)),
    (dimension_linear_image_le _ _).trans (dimension_unique_fiber_le hA g h₁ h₂)⟩

lemma canonical_membership :
    (∃ Q∈canonical A, CutRep V Q) ↔ ∃ P∈A, CutRep V P := by
  constructor
  · rintro ⟨Q,⟨⟨P,R⟩,⟨hP,hR⟩,rfl⟩,hQ⟩
    exact ⟨P,hP,hR.same_range.mpr hQ⟩
  · rintro ⟨P,hP,hV⟩
    obtain ⟨Q,hQ⟩ := represents_exists P
    exact ⟨Q,⟨(P,Q),⟨hP,hQ⟩,rfl⟩,hQ.same_range.mp hV⟩

lemma history_canonical : FamilyHistory (canonical A) b n V ↔ FamilyHistory A b n V := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step _ hf hg bd test ih =>
      exact .step ih hf hg bd (fun e => canonical_membership.mp (test e))
  intro h
  induction h with
  | start => exact .start
  | step _ hf hg bd test ih =>
    exact .step ih hf hg bd (fun e => canonical_membership.mpr (test e))

theorem canonical_outputs (A : Set CutMat) (m r : ℕ) :
    familyOutputs (canonical A) m r = familyOutputs A m r := by
  ext y
  simp only [familyOutputs,Set.mem_ofPred_eq,history_canonical]

def Menu (m r h : ℕ) : Prop :=
  ∃ A : Set CutMat, Semi (fun P => P∈A) ∧ dimension A=h ∧
    (∀ P∈A, Projector P ∧ ∃ V : Space ℝ, FamilyHistory A r 4 V ∧ CutRep V P) ∧
    (interior (familyOutputs A m r)).Nonempty

def MenuMinimum (m r h : ℕ) : Prop := IsLeast {q | Menu m r q} h

#print axioms Projector.uniq
#print axioms canonical_dimension
#print axioms canonical_outputs
end
end MF25.PrefixFreedom
