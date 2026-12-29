module

public import RankCompetition.TR05.JetTerminalFlexSixPoly

/-!
Capacity from the dimension inequality, using either a full cone or its boundary ray.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Six

variable {A B C r n j w s m k u l x y a b g : ℕ}

namespace Poly

open Five.Poly (bonus delta)

def Bound (A g B r n k u m s : ℕ) : Prop :=
  Check A g (A*B-r) k (bonus u) (demand A g n k (max u 1) m s) (target A g B r)

instance (A g B r n k u m s : ℕ) : Decidable (Bound A g B r n k u m s) := by
  unfold Bound
  infer_instance

theorem pay (hn : 0<n) (hr : r < A*B)
    (h : Bound A g B r n k u m s) (hx : x = a+g*y) (hy : y = a+b)
    (hd : (r+A*x)*(B+x+y+C+(A-2)) ≤ A*(B+x+y)*C) :
    Four.fee (n+x) (u+a)+(m+(A-2-g)*x) ≤ (k+y)*(C-(s+(g+1)*x)) := by
  let D := A*B-r
  have hp : 0<D+A*y := by unfold D; omega
  have he : D+r=A*B := by unfold D; omega
  have h₀ : (r+A*x)*(B+x+y+(A-2)) ≤ (D+A*y)*C := by
    nlinarith only [hd,congrArg (·*C) he]
  have ht := compare h a b
  rw [demand_eq,target_eq,show delta g a b=x by rw [delta,hx,hy],← hy] at ht
  apply Five.Poly.cancel (by omega) hp
  refine ht.trans ?_
  rw [mul_left_comm (D+A*y) (k+y)]
  exact Nat.mul_le_mul_left (k+y) h₀

/-- The free width is constant on the lower boundary ray. -/
def Floor (A g B r l : ℕ) : Prop :=
  0 < l ∧ ((g=1 ∧ l ≤ B+A) ∨
    ((A*B-r)*(l-1) < r*(B+(A-2)) ∧
      A*(l-1)+(A*B-r)*(g+1)*g ≤ A*g*(B+(A-2))+r*(g+1)))

instance (A g B r l : ℕ) : Decidable (Floor A g B r l) := by
  unfold Floor
  infer_instance

theorem room (hr : r < A*B) (h : Floor A g B r l) (hx : x = g*y)
    (hd : (r+A*x)*(B+x+y+C+(A-2)) ≤ A*(B+x+y)*C) (hc : B+x+y+A ≤ C) :
    l+(g+1)*x ≤ C := by
  obtain ⟨hl,h|⟨hp,hs⟩⟩ := h
  · rw [h.1,one_mul] at hx
    rw [h.1,hx]
    omega
  let D := A*B-r
  have he : D+r=A*B := by unfold D; omega
  have h₀ : (r+A*x)*(B+x+y+(A-2)) ≤ (D+A*y)*C := by
    nlinarith only [hd,congrArg (·*C) he]
  have h₁ : (D+A*y)*(l-1+(g+1)*x) < (r+A*x)*(B+x+y+(A-2)) := by
    rw [hx]
    unfold D
    nlinarith only [hp,Nat.mul_le_mul_right y hs]
  have := Nat.lt_of_mul_lt_mul_left (h₁.trans_le h₀)
  omega

theorem flat (h : Four.fee n u + m ≤ k*(l-s))
    (hs : g*(max u 1+(A-2-g)) ≤ l-s) (hl : l+(g+1)*x ≤ C) (hx : x=g*y) :
    Four.fee (n+x) u+(m+(A-2-g)*x) ≤ (k+y)*(C-(s+(g+1)*x)) := by
  have he : Four.fee (n+x) u = Four.fee n u + max u 1*x := by
    unfold Four.fee
    by_cases hu : u=0
    · subst u
      rw [max_eq_right (Nat.zero_le 1), one_mul, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hu, ite_eq_right hu,max_eq_left (by omega)]
      ring
  rw [he]
  refine le_trans ?_ (Nat.mul_le_mul_left (k+y) (by omega : l-s ≤ C-(s+(g+1)*x)))
  rw [hx]
  nlinarith only [h,Nat.mul_le_mul_right y hs]

end Poly

end Six

end RankCompetition.TR05.Jet.Terminal
