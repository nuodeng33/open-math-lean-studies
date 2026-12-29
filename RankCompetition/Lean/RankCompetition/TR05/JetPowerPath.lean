module

public import RankCompetition.TR05.JetColor

/-!
One polynomial path visits several coefficient rows, with a scalar parameter separating its orders.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q H R J : Type} {E : Chart H R} {A : Chart K Q}
    (s : Band.Split E A J) [Fintype K] {m : ℕ}
    (a : J) (c : Fin m → J) (x : ℝ) (p : K → ℝ[X])

def powerPath (h : H) :=
  paintPoly s a p h + ∑ j, C (turnDir s a (c j) h * x^j.val) * X^j.val

theorem path_eval (t : ℝ) :
    ev (powerPath s a c x p) t = ev (paintPoly s a p) t +
      ∑ j, (x^j.val * t^j.val) • turnDir s a (c j) := by
  funext h
  simp only [powerPath,ev,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval_add,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact congrArg (_ + ·) (sum_congr rfl (fun j _ => by ring))

theorem path_tail (t : ℝ) : s.tail (ev (powerPath s a c x p) t) = ev p t := by
  rw [path_eval,map_add,ev_rest,map_sum]
  simp [turnDir,s.paint_tail]

variable [DecidableEq J]

def flagVal (a b : J) : ℝ := if b = a then 1 else 0

omit [Fintype K] in
theorem difference (b u : J) : s.rate b (turnDir s a u) = flagVal u b - flagVal a b := by
  have ha : s.tone b (s.paint a 0) = flagVal a b := by
    rw [s.color]; unfold flagVal; split <;> simp_all
  exact eq_sub_of_add_eq' (by rw [← ha]; exact turn_rate s a u b)

def rowPoly (b : J) : ℝ[X] :=
  C (flagVal a b) + ∑ j, C ((flagVal (c j) b - flagVal a b)*x^j.val) * X^j.val

theorem path_tone (t : ℝ) (b : J) :
    s.tone b (ev (powerPath s a c x p) t) = (rowPoly a c x b).eval t := by
  rw [path_eval,← one_smul ℝ (∑ j, (x^j.val * t^j.val) • turnDir s a (c j)),
    s.affine,ev_tone,one_mul,map_sum]
  simp only [rowPoly,eval_add,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,map_smul,
    smul_eq_mul,difference]
  apply congrArg (flagVal a b + ·)
  exact sum_congr rfl (fun j _ => by ring)

end RankCompetition.TR05.Jet
