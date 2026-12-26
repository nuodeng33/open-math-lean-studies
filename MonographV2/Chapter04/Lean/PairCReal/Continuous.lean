module

public import PairCReal.Forward

/-! PAIR-CHARTS. Coefficientwise continuity of the recovered ordinary coordinates. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {α : Type*} [TopologicalSpace α] {F G : α → ℝ[X]} {j d e w x y : α → ℝ}
  {z : α → Base} {m : α → MainRows}

lemma cont_data (hf : ContRows F) (hd : Continuous d) (he : Continuous e) (hw : Continuous w)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => data (F i) (d i) (e i) (w i) (x i) (y i)) := by
  have h₆ := hf 6
  have h₅ := hf 5
  have h₃ := hf 3
  apply continuous_pi
  intro i
  fin_cases i <;> simp [data,residue] <;> fun_prop

lemma cont_quartD (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => quartD (F i) (G i)) :=
  ((hf 22).div_const _).sub (hg 6)

lemma cont_quartE (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => quartE (F i) (G i)) :=
  ((hf 21).div_const _).sub (hg 5)

lemma cont_drop5 (hf : ContRows F) (n : ℕ) : Continuous (fun i => drop5 (F i) n) :=
  (hf _).sub ((hf _).mul (hf _))

lemma head_closed (hf : ContRows F) (hg : ContRows G) :
    IsClosed {i | HeadOK (F i) (G i)} :=
  isClosed_eq (((cont_drop5 hf 24).div_const _).sub (cont_drop5 hg 8))
    ((cont_quartD hf hg).neg.mul (cont_quartE hf hg))

lemma cont_baseZero (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => baseZero (F i) (G i)) :=
  cont_data hg (cont_quartD hf hg) (cont_quartE hf hg)
    continuous_const continuous_const continuous_const

lemma cont_jo (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => jo (F i) (G i)) := by
  have ht := cont_T (cont_baseZero hf hg)
  exact ((hf 20).sub ((ht 10).pow 2)).sub (continuous_const.mul (ht 8))

lemma cont_solveBase (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => solveBase (F i) (G i)) := by
  have hs := cont_baseZero hf hg
  have h := hf.sub (cont_core hs (cont_jo hf hg))
  have hb := (cont_T hs).mul (cont_L hs)
  have hu := (h 18).neg.div_const 2
  have hv := (h 17).neg.div_const 2
  exact cont_data hg (cont_quartD hf hg) (cont_quartE hf hg) hu hv
    ((((h 15).neg.div_const 2).sub (hu.mul (hb 13))).sub (hv.mul (hb 14)))

lemma cont_assign (hp : Continuous z) (hj : Continuous j) (hm : Continuous m) :
    Continuous (fun i => assign (z i) (j i) (m i)) := by
  refine hp.prodMk (Continuous.prodMk ?_ hm.snd)
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem cont_recover (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => recover (F i) (G i)) := by
  have hs := cont_solveBase hf hg
  have hj := cont_jo hf hg
  exact cont_assign hs hj (cont_restore hs (hf.sub (cont_core hs hj)))

end
end MultiplicationBudget.PairCReal
