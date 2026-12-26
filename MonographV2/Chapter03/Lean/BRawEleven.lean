import BRawNormalize
open Polynomial
namespace MultiplicationBudget.BRawRing
open OrderedB BRowBridge
noncomputable section
variable {K : Type} [CommRing K] [Nontrivial K] [Algebra ℚ K]
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

lemma recover_source {q:K[X]} {z:AffineB.Labels K} (h:AffineB.F z=q) :
    recover q (extract q z)=z := by rw [←h]; exact recover_extract z

lemma extract_rows {q:K[X]} {z:AffineB.Labels K} (h:AffineB.F z=q) :
    rows q (extract q z)=0 := by rw [←h]; exact original_rows z

lemma extract_clean {q:K[X]} (hq:Centered q 32) (w:RowInput K) (h:rows q w=0) :
    extract q (recover q w)=w := by
  have he:=(rows_zero_iff hq w).1 h
  have heq:=extract_recover hq w
  rw [he] at heq
  exact heq

def affineElevenLocalized (q:K[X]) (hq:Centered q 32) :
    {z:AffineB.Labels K×K // AffineB.h z.1*z.2=1 ∧ AffineB.F z.1=q} ≃
    {w:RowInput K×K // rows q w.1=0 ∧ AffineB.h (recover q w.1)*w.2=1} where
  toFun z:=⟨(extract q z.val.1,z.val.2),extract_rows z.property.2,by rw [recover_source z.property.2];exact z.property.1⟩
  invFun w:=⟨(recover q w.val.1,w.val.2),w.property.2,(rows_zero_iff hq w.val.1).1 w.property.1⟩
  left_inv z:=Subtype.ext (Prod.ext (recover_source z.property.2) rfl)
  right_inv w:=Subtype.ext (Prod.ext (extract_clean hq _ w.property.1) rfl)

/-- Original uncentered ordered 33-slot wire exactly equivalent to the
original eleven-row solution scheme, with both actual localization
conditions explicit (leading inverse j and guard inverse second slot). -/
def fullElevenFiberLocalized (p:K[X]) (hd:p.natDegree≤32) (j:K) (hj:p.coeff 32*j=1) :
    {w:Solutions p×K // AffineB.sourceGuard ((fullRawFiber p hd j hj) w.1).val*w.2=1} ≃
    {w:RowInput K×K // rows (normalized p j) w.1=0 ∧ AffineB.h (recover (normalized p j) w.1)*w.2=1} :=
  (fullAffineFiberLocalized p hd j hj).trans (affineElevenLocalized _ (normalized_centered hd j hj))

#print axioms affineElevenLocalized
#print axioms fullElevenFiberLocalized
end
end MultiplicationBudget.BRawRing
