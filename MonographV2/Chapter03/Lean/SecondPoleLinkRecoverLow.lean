import SecondPoleLinkRecovery
import SixthReciprocalTruncation

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1300000
variable {R : Type} [CommRing R] [Nontrivial R] (g : Grade R)

/-- The remaining four labels are recovered before specializing to the
square-zero ring. The second quotient need only be known above degree 8. -/
theorem recover_low {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (h : Above g Y 20) (hT : g.Good T) (h16 : g.pure 16 (Y.coeff 16))
    (h7 : g.pure 3 ((pOf Y T).coeff 7))
    (h6 : g.pure 2 ((shiftR0 (Y/ₘT) (vOf Y T)).coeff 6))
    (h5 : g.pure 1 ((shiftR0 (Y/ₘT) (vOf Y T)).coeff 5))
    (h3 : g.pure 3 ((shiftR0 (Y/ₘT) (vOf Y T)).coeff 3)) :
    Above g Y 15 := by
  let Q := Y/ₘT
  let V := vOf Y T
  let H := Q/ₘV
  have hv : Centered V 8 := v_top hy ht
  have hV : g.Good V := (h.weaken (by decide : 20≤24)).v hT ht
  have hQ : Above g Q 8 := h.quotient hT ht (by decide) (by decide)
  have hH : g.Good H := hQ.quotient_whole hV hv (by decide) (by decide)
  have aux (k : ℕ) (hk : g.pure k ((shiftR0 Q V).coeff k)) : g.pure k (Q.coeff k) := by
    have hh : shiftR0 Q V+V*H=Q := modByMonic_add_div _ _
    have hs := congrArg (fun p : R[X] => p.coeff k) hh
    change (shiftR0 Q V+V*H).coeff k=Q.coeff k at hs
    rw [coeff_add] at hs
    rw [←hs]
    exact g.add hk (g.good_mul hV hH k)
  have hq7 : g.pure 7 (Q.coeff 7) := by
    have hh : pOf Y T+T*V=Q := modByMonic_add_div _ _
    have hs := congrArg (fun p : R[X] => p.coeff 7) hh
    change (pOf Y T+T*V).coeff 7=Q.coeff 7 at hs
    rw [coeff_add] at hs
    rw [←hs]
    exact g.add (g.period (by decide) h7) (g.good_mul hT hV 7)
  have hq6 := aux 6 (g.period (by decide) h6)
  have hq5 := aux 5 (g.period (by decide) h5)
  have hq3 := aux 3 h3
  have hp : Above g (Y/ₘT) 5 := ((hQ.lower (k:=7) hq7).lower hq6).lower hq5
  have h17 : Above g Y 17 := hp.recover hT ht (by decide)
  have hq4 : Above g (Y/ₘT) 4 :=
    (h17.lower (k:=16) h16).quotient hT ht (by decide) (by decide)
  exact (hq4.lower (k:=3) hq3).recover hT ht (by decide)

#print axioms recover_low

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
