import BRingCoords
open Polynomial
namespace MultiplicationBudget.BOrderedRing
open OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1200000
variable {K : Type} [CommRing K]

lemma F_eq (x : Labels K) : AffineB.F x = output (decode x).1 (decode x).2 := by
  have he : x 29 + x 21 * (x 15 - x 13) + x 13 * (x 23 - x 21) = AffineB.seventh x := by
    unfold AffineB.seventh
    ring
  simp only [output,Prefix.last,Prefix.octic,pref,crown,decode,low_eval,smul_eq_C_mul,
    he,add_sub_cancel,AffineB.F,AffineB.twelfth,AffineB.octic,AffineB.adj,AffineB.term,
    AffineB.residual,add_assoc]

lemma h_eq (x : Labels K) : AffineB.h x = (decode x).1.h := rfl
lemma sourceGuard_eq (x:Labels K) : AffineB.sourceGuard x = pivot (AffineB.params x) := rfl

def forwardLabels (x:Labels K) : Labels K := encode (forward (AffineB.params x))
def inverseLabels [Algebra ℚ K] (z:Labels K) (j:K) : Labels K :=
  AffineB.slots (inverse (decode z) j)

theorem forwardLabels_value (x:Labels K) : AffineB.F (forwardLabels x)=AffineB.source x := by
  rw [F_eq,forwardLabels,decode_encode,forward_value]
  rfl

theorem forwardLabels_guard (x:Labels K) : AffineB.h (forwardLabels x)=AffineB.sourceGuard x := by
  rw [h_eq,forwardLabels,decode_encode,forward_guard,sourceGuard_eq]

variable [Algebra ℚ K]

theorem inverseLabels_guard (z:Labels K) (j:K) :
    AffineB.sourceGuard (inverseLabels z j)=AffineB.h z := by
  rw [sourceGuard_eq,inverseLabels,AffineB.params_slots,inverse_guard,h_eq]

theorem inverseLabels_forward (x:Labels K) (j:K) (h:AffineB.sourceGuard x*j=1) :
    inverseLabels (forwardLabels x) j=x := by
  rw [inverseLabels,forwardLabels,decode_encode,inverse_forward _ _ (sourceGuard_eq x ▸ h),
    AffineB.slots_params]

theorem forwardLabels_inverse (z:Labels K) (j:K) (h:AffineB.h z*j=1) :
    forwardLabels (inverseLabels z j)=z := by
  rw [forwardLabels,inverseLabels,AffineB.params_slots,forward_inverse _ _ (h_eq z ▸ h),
    encode_decode]

theorem inverseLabels_value (z:Labels K) (j:K) (h:AffineB.h z*j=1) :
    AffineB.source (inverseLabels z j)=AffineB.F z := by
  rw [←forwardLabels_value,forwardLabels_inverse _ _ h]

/-- Actual centered ordered source and original affine31 scheme on the
localized guard, preserving inverse witness and arbitrary nilpotents. -/
def centeredLocalized :
    {x:Labels K×K // AffineB.sourceGuard x.1*x.2=1} ≃
    {z:Labels K×K // AffineB.h z.1*z.2=1} where
  toFun x:=⟨(forwardLabels x.val.1,x.val.2),by rw [forwardLabels_guard];exact x.property⟩
  invFun z:=⟨(inverseLabels z.val.1 z.val.2,z.val.2),by rw [inverseLabels_guard];exact z.property⟩
  left_inv x:=Subtype.ext (Prod.ext (inverseLabels_forward _ _ x.property) rfl)
  right_inv z:=Subtype.ext (Prod.ext (forwardLabels_inverse _ _ z.property) rfl)

def centeredFiberLocalized (q:K[X]) :
    {x:Labels K×K // AffineB.sourceGuard x.1*x.2=1 ∧ AffineB.source x.1=q} ≃
    {z:Labels K×K // AffineB.h z.1*z.2=1 ∧ AffineB.F z.1=q} where
  toFun x:=⟨(forwardLabels x.val.1,x.val.2),by
     refine ⟨?_,?_⟩
     · rw [forwardLabels_guard];exact x.property.1
     · rw [forwardLabels_value];exact x.property.2⟩
  invFun z:=⟨(inverseLabels z.val.1 z.val.2,z.val.2),by
     refine ⟨?_,?_⟩
     · rw [inverseLabels_guard];exact z.property.1
     · rw [inverseLabels_value _ _ z.property.1];exact z.property.2⟩
  left_inv x:=Subtype.ext (Prod.ext (inverseLabels_forward _ _ x.property.1) rfl)
  right_inv z:=Subtype.ext (Prod.ext (forwardLabels_inverse _ _ z.property.1) rfl)

omit [Algebra ℚ K] in
/-- Actual raw33 gate expression on the monic centered slice, not a
substituted surrogate polynomial map. -/
theorem centered_raw_value (x:Labels K) :
    raw (assemble (AffineB.params x).1 (AffineB.params x).2.1 (AffineB.params x).2.2)=AffineB.source x := by
  exact OrderedB.centered_raw _ _ _

#print axioms centeredLocalized
#print axioms centeredFiberLocalized
#print axioms centered_raw_value
end
end MultiplicationBudget.BOrderedRing
