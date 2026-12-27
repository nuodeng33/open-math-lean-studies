import SecondPoleLinkPeakDirectionCorners
import SecondPoleLinkPeakDirectionCDone
import SecondPoleLinkPeakDirectionXDone
import SecondPoleLinkPeakDirectionRDone
import SecondPoleLinkPeakDirectionTDone
import SecondPoleLinkPeakDirectionSDone
import SecondPoleLinkPeakDirectionFDone

/- Exhaustion of the thirteen residual possibilities. Only the named
archival certificates are arguments of the top-level exclusion. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (hasPole)
section
variable {K Γ : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [LinearOrderedCommGroupWithZero Γ] {V : Valuation K Γ} {A L : K} {z : Fin 11→K}
    [CharP (ResidueField V.valuationSubring) 31]

theorem Corner.excluded (B : Pending.Boundary) {d : Key} (h : Corner (picture V z) d)
    (p : Chart V A L z d.i d.t d.o) (u : hasPole V (z 4)=d.u)
    (c : hasPole V (z 6)=d.c) : False := by
  cases h with
  | te0001w => exact p.no_0001w B u c
  | te0001b => exact p.no_0001b B u c
  | te0101w => exact p.no_0101w u c
  | te0300b vc vd vt => exact p.no_0300b u c vd vt vc
  | te0310r vc vd vf vs vt => exact p.no_0310r c vd vt vc vf vs
  | te0401w => exact p.no_0401w u c
  | te0401b vd vf vg vr vs _ => exact p.no_t_bound c vd vf vg vr vs
  | te0411b vd vf vg vr vs _ => exact p.no_t_bound c vd vf vg vr vs
  | te1000w vb vd vg vr vs vt vu vx => exact p.no_f_bound u vb vd vg vr vs vt vu vx
  | te1001w vb vd vg vr vs vt vu vx => exact p.no_f_bound u vb vd vg vr vs vt vu vx
  | te2000w vb vc vd vg vr vt _ => exact p.no_s_bound c vb vc vd vg vr vt
  | te2010w vb vc vd vg vr vt => exact p.no_s_bound c vb vc vd vg vr vt
  | te2310b _ vd vg _ _ => exact p.no_2310b vd vg

end

#print axioms Corner.excluded

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
