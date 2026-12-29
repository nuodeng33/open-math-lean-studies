module

public import RankCompetition.TR05.JetTerminalFlexFivePoly

/-!
Use the dimension inequality to cover the total number of angular and
radial slots at every point of a two-parameter family.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

namespace Poly

def bonus (u : ℕ) := if u=0 then 0 else 1

theorem cancel {D : ℕ} (hn : 0<n) (hd : 0<D)
    (h : D*(n*(max u 1+a)+m+k*s)+bonus u ≤ D*(k*C)) :
    Four.fee n (u+a)+m ≤ k*(C-s) := by
  rw [Nat.mul_sub]
  by_cases hu : u=0
  · subst u
    rw [bonus,ite_eq_left rfl, add_zero, max_eq_right (Nat.zero_le 1), mul_add n 1 a,
      mul_one] at h
    have hp := Nat.le_of_mul_le_mul_left h hd
    rw [zero_add,Four.fee]
    split
    · omega
    · omega
  · rw [bonus,ite_eq_right hu,max_eq_left (by omega : 1≤u)] at h
    have hp := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_succ_le h)
    rw [Four.fee,ite_eq_right (by omega)]
    omega

def Bound (g B r n k u m s : ℕ) : Prop :=
  Check g (5*B-r) k (bonus u) (demand g n k (max u 1) m s) (target g B r)

instance (g B r n k u m s : ℕ) : Decidable (Bound g B r n k u m s) := by
  unfold Bound
  infer_instance

theorem pay (hn : 0<n) (hr : r < 5*B)
    (h : Bound g B r n k u m s) (hx : x = a+g*y) (hy : y = a+b)
    (hd : (r+5*x)*(B+x+y+C+3) ≤ 5*(B+x+y)*C) :
    Four.fee (n+x) (u+a)+(m+(3-g)*x) ≤ (k+y)*(C-(s+(g+1)*x)) := by
  let D := 5*B-r
  have hp : 0<D+5*y := by unfold D; omega
  have he : D+r=5*B := by unfold D; omega
  have h₀ : (r+5*x)*(B+x+y+3) ≤ (D+5*y)*C := by
    nlinarith only [hd,congrArg (·*C) he]
  have ht := compare h a b
  rw [demand_eq,target_eq,show delta g a b=x by rw [delta,hx,hy],← hy] at ht
  apply cancel (by omega) hp
  refine ht.trans ?_
  rw [mul_left_comm (D+5*y) (k+y)]
  exact Nat.mul_le_mul_left (k+y) h₀

/-- At the lower endpoint of four ranges the free width is constant. -/
def Floor (g B r l : ℕ) : Prop :=
  0 < l ∧ ((g=1 ∧ l ≤ B+5) ∨
    ((5*B-r)*(l-1) < r*(B+3) ∧
      5*(l-1)+(5*B-r)*(g+1)*g ≤ 5*g*(B+3)+r*(g+1)))

instance (g B r l : ℕ) : Decidable (Floor g B r l) := by
  unfold Floor
  infer_instance

theorem room (hr : r < 5*B) (h : Floor g B r l) (hx : x = g*y)
    (hd : (r+5*x)*(B+x+y+C+3) ≤ 5*(B+x+y)*C) (hc : B+x+y+5 ≤ C) :
    l+(g+1)*x ≤ C := by
  obtain ⟨hl,h|⟨hp,hs⟩⟩ := h
  · rw [h.1,one_mul] at hx
    rw [h.1,hx]
    omega
  let D := 5*B-r
  have he : D+r=5*B := by unfold D; omega
  have h₀ : (r+5*x)*(B+x+y+3) ≤ (D+5*y)*C := by
    nlinarith only [hd,congrArg (·*C) he]
  have h₁ : (D+5*y)*(l-1+(g+1)*x) < (r+5*x)*(B+x+y+3) := by
    rw [hx]
    unfold D
    nlinarith only [hp,Nat.mul_le_mul_right y hs]
  have := Nat.lt_of_mul_lt_mul_left (h₁.trans_le h₀)
  omega

theorem flat (h : Four.fee n u + m ≤ k*(l-s))
    (hs : g*(max u 1+(3-g)) ≤ l-s) (hl : l+(g+1)*x ≤ C) (hx : x=g*y) :
    Four.fee (n+x) u+(m+(3-g)*x) ≤ (k+y)*(C-(s+(g+1)*x)) := by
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

end Five

end RankCompetition.TR05.Jet.Terminal
