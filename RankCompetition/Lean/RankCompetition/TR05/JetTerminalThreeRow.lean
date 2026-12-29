module

public import RankCompetition.TR05.JetTerminalThreeCost

/-!
Local width and room inequalities, including the zero-excess case.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RankCompetition.TR05.Jet.Terminal.Three

variable {a b r H d x y z w : ℕ}

theorem terminal_count {u w l t : ℕ} (h₁ : H+u = w+t) (h₂ : l+d = x)
    (h₃ : w*d+t*x < H*x) : x*u+1 ≤ w*l := by
  have hm := congrArg (fun n : ℕ => n*x) h₁
  have hn := congrArg (fun n : ℕ => w*n) h₂
  nlinarith only [hm,hn,h₃]

theorem Budget.moved (G : Budget a b r H d) (B : Balanced r x y z)
    (hu : 0 < x-(a-y)) :
    x-(a-y) < min (a-y) (a-z) ∧
    x*(x-(a-y))+1 ≤ min (a-y) (a-z) * (b-y-z) := by
  have hc := B
  unfold Balanced at hc
  have hs := G.sum
  have hp := G.gap
  have hr := G.right
  have hd := G.right_bound
  have hl : b-y-z+d = x := by omega
  constructor
  · exact lt_min (by omega) (by omega)
  by_cases hy : y ≤ z
  · rw [min_eq_right (by omega)]
    have hm := G.margin B (show a-z+z = a by omega)
    apply terminal_count (t:=0) (H:=H) (by omega) hl
    simpa only [zero_mul,add_zero] using hm
  · rw [min_eq_left (by omega)]
    have hm := G.reduced B (lt_of_not_ge hy) (show a-y+y = a by omega) (by omega)
    apply terminal_count (t:=1) (H:=H) (by omega) hl
    simpa only [one_mul] using hm

structure Row (a b x y z : ℕ) : Prop where
  pos : 0 < x
  small : x < a
  lower : a ≤ x+y
  upper : x+y ≤ b
  plain : x-(a-y) = 0 → x ≤ (a-z)*(b-y-z)
  moved : 0 < x-(a-y) → x-(a-y) < min (a-y) (a-z) ∧
    x*(x-(a-y))+1 ≤ min (a-y) (a-z) * (b-y-z)

theorem Budget.row (G : Budget a b r H d) (B : Balanced r x y z) :
    Row a b x y z := by
  have hc := B
  unfold Balanced at hc
  have hs := G.sum
  have hp := G.gap
  have hr := G.right
  have hd := G.right_bound
  have ha := G.left
  have ht := G.half
  refine ⟨by omega,by omega,by omega,by omega,?_,G.moved B⟩
  intro he
  exact G.plain B (by omega)

end RankCompetition.TR05.Jet.Terminal.Three
