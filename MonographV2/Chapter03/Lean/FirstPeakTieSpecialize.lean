import FirstPeakTieTrace
import FirstPeakPoleRows

/-! Derive a trace at x=s=r=0 and an unrestricted quartic on the original tied chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Tie
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K}

def face (A : ValuationSubring K) (w : RowInput K) := shadow A w w.t 0 0 0

theorem specialize (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (ht : A.valuation w.t≤1) (hs : A.valuation w.s≤1)
    (hr : A.valuation w.r≤1) (hz : 1<A.valuation w.c) :
    let y := face A w
    A.valuation w.s<1 ∧ A.valuation w.r<1 ∧ PoleRows y ∧
      Trace A (point Y w) (trial (X^32) y 0) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have row := h.pole_rows hc ht hs hr hz
  have s : red A w.s=0 := row.1
  have r : red A w.r=0 := row.2.1
  have u : shadow A w w.t 0 w.s w.r=face A w := by
    simp only [shadow,face,s,r,red_zero]
  rw [u] at row
  refine ⟨(red_vanish hs).mp s,(red_vanish hr).mp r,row,?_⟩
  let p := liftTo A (entry Y w) (h.p11 hc)
  let a := h.overW (liftTo A w.t ht) 0 (liftTo A w.s hs) (liftTo A w.r hr)
  let d := trial h.overY a p
  have up : d.transport A.subtype=point Y w := by
    have z := trial_map (rat A.subtype) h.overY_top a p
    change d.transport A.subtype=trial (h.overY.map A.subtype) (mapInput (rat A.subtype) a)
      (entry Y w) at z
    unfold a at z
    rw [h.overY_up,h.overW_up,trial,original_prefix h.center] at z
    exact z
  have down : d.transport (residue A)=trial (X^32) (face A w) 0 := by
    have z := trial_map (rat (residue A)) h.overY_top a p
    have ep : residue A p=0 := by
      rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
      exact h.slope_p hc ht hs hr hz
    change d.transport (residue A)=trial (h.overY.map (residue A))
      (mapInput (rat (residue A)) a) (residue A p) at z
    unfold a at z
    rw [h.overY_down,h.overW_down,ep] at z
    exact z.trans (congrArg (fun x => trial (X^32) x 0) u)
  rw [←up,←down]
  exact transported _ h.overY_top (prefix_top h.overY a p)

omit [Algebra PencilField K] in
theorem conditions {u : RowInput K} (h : PoleRows u) :
    let d := trial (X^32) u 0
    neutral d 6=0 ∧ neutral d 5=0 ∧ neutral d 3=0 ∧ (pOf d.Y d.T).coeff 7=0 := by
  obtain ⟨_,_,n,_,_,f⟩ := h
  let d := trial ((X:K[X])^32) u 0
  change d.V.coeff 4*0-(pOf d.Y d.T).coeff 7=0 at n
  have z : (pOf d.Y d.T).coeff 7=0 := by linear_combination -n
  have a (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : neutral d i=0 := by
    have k := f i hi
    change (pOf d.Y d.T).coeff i+2*d.t*d.L.coeff i-(pOf d.Y d.T).coeff 8*d.V.coeff i=0 at k
    dsimp only [neutral]
    linear_combination -k
  exact ⟨a 6 (by decide),a 5 (by decide),a 3 (by decide),z⟩

#print axioms specialize
#print axioms conditions
end Tie
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
