module

public import LogRank.ApproximationBudget

/-! Push a signed change of marginal through a local input map.
A quarter of the change leaves a strictly positive ambient law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

open scoped Classical in
def pushLaw (l : I → X) (a : I → ℝ) (x : X) :=
  ((Fintype.card X:ℝ)/Fintype.card I) * ∑ i, if l i = x then a i else 0

omit [Nonempty I] in
theorem mean_push (l : I → X) (a : I → ℝ) (g : X → ℝ) :
    mean (pushLaw l a) g = mean a (g ∘ l) := by
  classical
  have he : ∑ x, (∑ i, if l i = x then a i else 0)*g x = ∑ i, a i*g (l i) := by
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  unfold mean avg pushLaw
  simp only [mul_assoc,← mul_sum,he,Function.comp_apply]
  rw [div_eq_iff (by positivity)]
  ring

def move (l : I → X) (p : X → ℝ) (a w : I → ℝ) (x : X) :=
  p x + (pushLaw l w x - pushLaw l a x)/4

omit [Nonempty I] in
theorem mean_move (l : I → X) (p : X → ℝ) (a w : I → ℝ) (g : X → ℝ) :
    mean (move l p a w) g =
      mean p g + (mean w (g ∘ l) - mean a (g ∘ l))/4 := by
  rw [← mean_push l w,← mean_push l a]
  simp only [mean,avg,move,add_mul,div_mul_eq_mul_div,sub_mul,sum_add_distrib,
    sum_sub_distrib,← sum_div]
  ring

omit [Nonempty I] in
theorem Lifted.move_pos (e : Lifted l a p) (hw : Law w) (x : X) :
    0 < move l p a w x := by
  classical
  let g (i : X) : ℝ := if i=x then 1 else 0
  have ht := e.control g (by intro i; unfold g; split <;> norm_num)
  have hm := mean_nonneg hw (g := g ∘ l)
    (by intro i; simp only [Function.comp_apply,g]; split <;> norm_num)
  rw [← mean_push l a] at ht
  rw [← mean_push l w] at hm
  simp only [mean,avg,g,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at ht hm
  have hn : 0 < (Fintype.card X:ℝ) := by positivity
  field_simp at ht hm
  unfold move
  linarith only [ht,hm,e.target x]

theorem Lifted.move_law (e : Lifted l a p) (hw : Law w) : Law (move l p a w) := by
  refine ⟨fun i => (e.move_pos hw i).le,?_⟩
  have hm := mean_move l p a w (fun _ => 1)
  change _ = mean p (fun _ => 1) + (mean w (fun _ => 1) - mean a (fun _ => 1))/4 at hm
  rw [mean_one e.full,mean_one hw,mean_one e.small] at hm
  simpa [mean,avg,div_eq_iff (by positivity : (Fintype.card X:ℝ) ≠ 0)] using hm

end LogRank.Signal
