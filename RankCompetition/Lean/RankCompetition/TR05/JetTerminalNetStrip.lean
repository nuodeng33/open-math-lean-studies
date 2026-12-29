module

public import RankCompetition.TR05.JetTerminalNetLast

/-!
Express the all-primary case in terms of the spatial codimension alone.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
theorem strip {A B C : ℕ} (ha : 4≤A) (hab : A≤B) (hbc : B≤C) (hcr : C<r)
    (hbound : r*(A+B+C-2) ≤ A*B*C) (hs : (A-1)*(A*B-r) ≤ A*(A+B-4)) :
    ∃ D : Net (Fin A), D.Valid B C r := by
  have hr : 0<r := by omega
  have h₂ : r<A*B := by
    exact Nat.lt_of_mul_lt_mul_right
      ((Nat.mul_lt_mul_of_pos_left (by omega : C<A+B+C-2) hr).trans_le hbound)
  have hh : A+B-1 ≤ A*B-r := by
    have h₄ := Nat.lt_of_mul_lt_mul_left
      (show C*(A+B-2) < C*(A*B-r) from by
        have h₅ := Nat.mul_lt_mul_of_pos_right hcr (by omega : 0<A+B-2)
        have h₆ := congrArg (fun t => C*t) (Nat.sub_add_cancel h₂.le)
        rw [show A+B+C-2=A+B-2+C by omega] at hbound
        nlinarith only [h₅,h₆,hbound])
    omega
  have hc := (Nat.mul_le_mul_left (A-1) hh).trans hs
  have h₃ : 2*A+1 ≤ B := by
    have hm := congrArg (fun t => t*(A+B-1)) (show A-1+1=A by omega)
    have hm' := congrArg (fun t => A*t) (show A+B-4+3=A+B-1 by omega)
    nlinarith only [hm,hm',hc,show A+B-1+1=A+B by omega]
  refine final_strip ha hab hbc hcr hbound (by omega) ?_
  have h₄ := congrArg (fun t => t*(A*B-r)) (show A-2+1=A-1 by omega)
  have h₅ := congrArg (fun t => (A-2)*t) (show A*B-r-A+A=A*B-r by omega)
  have h₆ := congrArg (fun t => t*A) (show A-2+2=A by omega)
  have h₇ := congrArg (fun t => A*t) (show A+B-4+4=A+B by omega)
  nlinarith only [h₄,h₅,h₆,h₇,hs,Nat.sub_add_cancel h₂.le]

end Net

end Terminal

end RankCompetition.TR05.Jet
