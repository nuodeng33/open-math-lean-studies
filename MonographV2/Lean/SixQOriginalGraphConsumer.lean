import SixOuterGraphEmbedding
import SixSourceQOuterConsumer
open Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

def sixQFamilyOps (sig:ℤ):Array GraphOp :=
  if sig= -1 then sixOuterMinusOps else sixOuterPlusOps
def sixQFamilyEnds (sig:ℤ):Array ℕ :=
  if sig= -1 then sixOuterMinusEnds else sixOuterPlusEnds
def sixQFamilyMap (sig:ℤ)(j:ℕ):ℕ :=
  if sig= -1 then sixOuterMinusMapFn j else sixOuterPlusMapFn j

theorem sixQFamily_realizes (sig:ℤ) (hsig:sig= -1∨sig=1) (z:ℕ→ℝ) :
    GraphRealizes (sixQFamilyOps sig) z (evalGraphReal (sixQFamilyOps sig) z) := by
  rcases hsig with rfl|rfl
  · simpa [sixQFamilyOps] using evalGraphReal_realizes _ z sixOuterMinus_topological
  · simpa [sixQFamilyOps] using evalGraphReal_realizes _ z sixOuterPlus_topological

theorem sixQFamily_actualResidual (sig:ℤ) (hsig:sig= -1∨sig=1)
    (z v:ℕ→ℝ) (hv:GraphRealizes (sixQFamilyOps sig) z v) (i:Fin 12):
    v (sixQFamilyEnds sig)[i.val]! =
      sixTauActualResidual (fun j=>v (sixQFamilyMap sig j)) i := by
  rcases hsig with rfl|rfl
  · simpa [sixQFamilyOps,sixQFamilyEnds,sixQFamilyMap] using
      sixOuterMinus_actualResidual z v (by simpa [sixQFamilyOps] using hv) i
  · simpa [sixQFamilyOps,sixQFamilyEnds,sixQFamilyMap] using
      sixOuterPlus_actualResidual z v (by simpa [sixQFamilyOps] using hv) i

theorem sixQFamily_ordinaryInput (sig:ℤ) (hsig:sig= -1∨sig=1)
    (z v:ℕ→ℝ) (hv:GraphRealizes (sixQFamilyOps sig) z v)
    (j:Fin 38) (h12:j.val≠12) (h13:j.val≠13) (h15:j.val≠15):
    v (sixQFamilyMap sig j.val)=z (sixOuterSourceIndex j.val) := by
  rcases hsig with rfl|rfl
  · simpa [sixQFamilyMap] using sixOuterMinus_ordinaryInput z v
      (by simpa [sixQFamilyOps] using hv) j h12 h13 h15
  · simpa [sixQFamilyMap] using sixOuterPlus_ordinaryInput z v
      (by simpa [sixQFamilyOps] using hv) j h12 h13 h15

theorem sixQFamily_preprocessed (sig:ℤ) (hsig:sig= -1∨sig=1)
    (z v:ℕ→ℝ) (hv:GraphRealizes (sixQFamilyOps sig) z v):
    v (sixQFamilyMap sig 12)=z 11*z 12 ∧
    v (sixQFamilyMap sig 13)=z 11^2*z 13 ∧
    v (sixQFamilyMap sig 15)=(sig:ℝ)*z 11^2 := by
  rcases hsig with rfl|rfl
  · simpa [sixQFamilyMap] using sixOuterMinus_preprocessed z v
      (by simpa [sixQFamilyOps] using hv)
  · simpa [sixQFamilyMap] using sixOuterPlus_preprocessed z v
      (by simpa [sixQFamilyOps] using hv)

/-- Actual original q-family real graph root, before preprocessing, yields
the already certified physical six-gate realization. The original raw
external input calibration is explicit, not an extra assumption on a target. -/
theorem sixSource_q_outer_from_original_graph (x:Fin 31→ℝ) (z:ℕ→ℝ) (sig:ℤ)
    (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57)
    (hsig:sig= -1∨sig=1) (hs:0<z 11)
    (hcal:let u:=sixCenteredInput x
      let c:=u 30/16
      let γ:=u 29
      let a:=sixSourceShiftSlots u c γ
      let d:=Real.sqrt |a 25|
      let T:=sixOuterScale (a 27) d (z 11)
      a 25=(sig:ℝ)*d^2 ∧ z 12=|a 27|/d ∧ z 13=a 28/d^2 ∧
      z 36=γ^2*T^3 ∧ z 37= -c*γ^2*T^4 ∧
      (∀ i:Fin 25,i≠0→i≠1→i≠3→
        z (sixOuterSourceIndex (12+i.val))=sixNormSlots T a (sixTauExternalSlot i)))
    (hzero:∀ i:Fin 12,evalGraphReal (sixQFamilyOps sig) z (sixQFamilyEnds sig)[i.val]! = 0):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  let v:=evalGraphReal (sixQFamilyOps sig) z
  let y:=fun j=>v (sixQFamilyMap sig j)
  have hr:=sixQFamily_realizes sig hsig z
  obtain ⟨hq,hξ,hp,hτ,hκ,hrest⟩:=hcal
  obtain ⟨hy12,hy13,hy15⟩:=sixQFamily_preprocessed sig hsig z v hr
  have h11y:=sixQFamily_ordinaryInput sig hsig z v hr (11:Fin 38) (by decide) (by decide) (by decide)
  have h37y:=sixQFamily_ordinaryInput sig hsig z v hr (37:Fin 38) (by decide) (by decide) (by decide)
  change y 11=z 36 at h11y
  change y 37=z 37 at h37y
  change y 12=z 11*z 12 at hy12
  change y 13=z 11^2*z 13 at hy13
  change y 15=(sig:ℝ)*z 11^2 at hy15
  have hroot(i:Fin 12):sixTauActualResidual y i=0:=
    (sixQFamily_actualResidual sig hsig z v hr i).symm.trans (hzero i)
  apply sixSource_q_outer_from_root x y (z 11) sig hg hdom hs _ hroot
  refine ⟨hq,h11y.trans hτ,h37y.trans hκ,?_,?_,hy15,?_⟩
  · rw [hy12,hξ,mul_comm]
  · rw [hy13,hp,mul_comm]
  · intro i h0 h1 h3
    have h0':i.val≠0:=fun h=>h0 (Fin.ext h)
    have h1':i.val≠1:=fun h=>h1 (Fin.ext h)
    have h3':i.val≠3:=fun h=>h3 (Fin.ext h)
    let j:Fin 38:=⟨12+i.val,by omega⟩
    have h:=sixQFamily_ordinaryInput sig hsig z v hr j (by dsimp [j];omega)
      (by dsimp [j];omega) (by dsimp [j];omega)
    exact h.trans (hrest i h0 h1 h3)

#print axioms sixSource_q_outer_from_original_graph
end
end ChapterSixVolume
