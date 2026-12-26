module

public import PairBReal.Recovery

/-! PAIR-CHARTS. Continuity of all recovered B coordinates and closedness of the ordinary head test. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {α : Type*} [TopologicalSpace α] {F G : α → ℝ[X]} {w x y : α → ℝ}

lemma cont_quartD (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => quartD (F i) (G i)) :=
  (continuous_const.mul (hg 10)).sub (hf 18)

lemma cont_quartE (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => quartE (F i) (G i)) :=
  (continuous_const.mul (hg 9)).sub (hf 17)

lemma cont_drop5 (hf : ContRows F) (n : ℕ) : Continuous (fun i => drop5 (F i) n) :=
  (hf _).sub ((hf _).mul (hf _))

lemma head_closed (hf : ContRows F) (hg : ContRows G) :
    IsClosed {i | HeadOK (F i) (G i)} :=
  isClosed_eq ((continuous_const.mul (cont_drop5 hg 12)).sub (cont_drop5 hf 20))
    ((cont_quartD hf hg).neg.mul (cont_quartE hf hg))

lemma cont_pivot (hf : ContRows F) (hg : ContRows G) (hw : Continuous w)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => pivot (F i) (G i) (w i) (x i) (y i)) := by
  have h₁ := cont_quartD hf hg
  have h₂ := cont_quartE hf hg
  have h₆ : Continuous (fun i => oct6 (F i) (G i)) := (hf 18).sub (hg 10)
  have h₅ : Continuous (fun i => oct5 (F i) (G i)) := (hf 17).sub (hg 9)
  have h₃ : Continuous (fun i => oct3 (F i) (G i)) :=
    ((cont_drop5 hf 20).sub (cont_drop5 hg 12)).add (h₆.mul h₅)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pivot,enter] <;> fun_prop

lemma cont_slot (hf : ContRows F) (hg : ContRows G) (n : ℕ) :
    Continuous (fun i => slot (F i) (G i) n) := by
  have hp : Continuous (fun i => pivot (F i) (G i) 0 0 0) :=
    cont_pivot hf hg continuous_const continuous_const continuous_const
  have hh := cont_H hp
  have hs := hg.sub (hh.mul (cont_L hp))
  exact ((hs 8).mul (hh n)).sub (hs n)

lemma cont_solveBase (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => solveBase (F i) (G i)) := by
  have hu := cont_slot hf hg 6
  have hv := cont_slot hf hg 5
  exact cont_pivot hf hg hu hv (((cont_slot hf hg 3).sub
    ((cont_quartE hf hg).mul hu)).sub ((cont_quartD hf hg).mul hv))

theorem cont_recover (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => recover (F i) (G i)) := by
  have hs := cont_solveBase hf hg
  exact hs.prodMk (cont_restore hs (hf.sub (cont_core hs)))

end
end MultiplicationBudget.PairBReal
