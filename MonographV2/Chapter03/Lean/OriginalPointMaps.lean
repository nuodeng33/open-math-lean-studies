import OriginalPresentations
open Polynomial
namespace MultiplicationBudget.BCoordAlgebra
open BRowBridge OrderedB BRawRing PresentedPoints
noncomputable section
variable {A : Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra A R] [Algebra ℚ R] [IsScalarTower ℚ A R]
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

omit [Nontrivial A] in
lemma target_center (q:A[X]) (hq:Centered q 32) : Centered (target q : R[X]) 32 :=
  centered_map (IsScalarTower.toAlgHom ℚ A R) (by decide) hq

def originalFiberEquiv (q:R[X]) (hq:Centered q 32) :
    {z:AffineB.Labels R // AffineB.F z=q} ≃ {w:RowInput R // rows q w=0} where
  toFun z:=⟨extract q z.val,extract_rows z.property⟩
  invFun w:=⟨recover q w.val,(rows_zero_iff hq w.val).1 w.property⟩
  left_inv z:=Subtype.ext (recover_source z.property)
  right_inv w:=Subtype.ext (extract_clean hq w.val w.property)

def originalPointEquiv (q:A[X]) (hq:Centered q 32) :
    Point (affineEquations q) R ≃ Point (rowEquations q) R :=
  (affinePointEquiv q).trans ((originalFiberEquiv _ (target_center q hq)).trans (elevenPointEquiv q hq).symm)

lemma toRows_value (q:A[X]) (hq:Centered q 32) (z:Point (affineEquations q) R) :
    (originalPointEquiv q hq z).val=rowUnpack (extract (target q) z.val) := rfl
lemma toAffine_value (q:A[X]) (hq:Centered q 32) (w:Point (rowEquations q) R) :
    ((originalPointEquiv q hq).symm w).val=recover (target q) (rowPack w.val) := rfl

variable {S:Type} [CommRing S] [Nontrivial S] [Algebra A S] [Algebra ℚ S] [IsScalarTower ℚ A S]
variable (f:R→ₐ[A] S)

omit [Nontrivial A] [Algebra ℚ A] [Nontrivial R] [Nontrivial S] [Algebra ℚ R] [Algebra ℚ S]
  [IsScalarTower ℚ A R] [IsScalarTower ℚ A S] in
lemma target_map (q:A[X]) : (target q : R[X]).map f.toRingHom=(target q:S[X]) := by
  unfold target
  rw [Polynomial.map_map]
  congr 1
  ext a
  exact f.commutes a

theorem toRows_natural (q:A[X]) (hq:Centered q 32) (v:Point (affineEquations q) R) :
    mapPoint f (rowEquations q) (originalPointEquiv q hq v) =
      originalPointEquiv q hq (mapPoint f (affineEquations q) v) := by
  apply Subtype.ext
  change f ∘ (originalPointEquiv q hq v).val = _
  rw [toRows_value,toRows_value]
  let φ:=f.restrictScalars ℚ
  have hz : AffineB.F v.val=(target q:R[X]) := (affinePointEquiv q v).property
  have h:=extract_map_on_fiber φ (target_center q hq) v.val hz
  change mapInput φ (extract (target q) v.val)=extract ((target q:R[X]).map f.toRingHom) (φ ∘ v.val) at h
  rw [target_map f q] at h
  change φ ∘ rowUnpack (extract (target q) v.val)=rowUnpack (extract (target q) (φ ∘ v.val))
  rw [←rowUnpack_map,h]

theorem toAffine_natural (q:A[X]) (hq:Centered q 32) (v:Point (rowEquations q) R) :
    mapPoint f (affineEquations q) ((originalPointEquiv q hq).symm v) =
      (originalPointEquiv q hq).symm (mapPoint f (rowEquations q) v) := by
  apply (originalPointEquiv q hq).injective
  rw [←toRows_natural f,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

#print axioms toRows_natural
#print axioms toAffine_natural
end
end MultiplicationBudget.BCoordAlgebra
