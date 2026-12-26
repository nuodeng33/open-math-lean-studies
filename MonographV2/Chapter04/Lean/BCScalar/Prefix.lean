module

public import BCScalar.Route

/-! PAIR-CHARTS. The recovered prefix is the actual fourth register of each simultaneous realization. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

lemma Stage.prefixB (h : Stage .B A W Y) (hg : G ∈ Y) (hd : D ∈ W)
    (mg : Head 20 G) (md : Head 12 D) : W = V (PairBReal.solveBase G D) := by
  obtain ⟨b,H₀,run⟩ := h.tower
  have he : b = 0 := by
    have eq := tilt12 run h.four hd md.monic md.degree
    rw [md.prev (by decide)] at eq
    linarith
  subst b
  obtain ⟨p,rfl,rfl⟩ := via_eq run h.four
  have hz : D-T p ∈ U p :=
    high_rep run.cap hd (by rw [md.degree];decide) md.monic (T_head p).monic
  obtain ⟨f,hf,g,hg',mf,mm,df,dg,low⟩ :=
    h.five.represent h.cap4 (by decide) hg mg.monic mg.degree
  change g.natDegree = 8 at dg
  have hc := h.four.cut run.cap (by decide) hg' (by omega)
  have hh := head_of_tilt mf df (by decide) (by rw [tilt12 run h.four hf mf df,mul_zero])
  have hi := head_of_tilt mm dg (by decide) (by rw [tilt8 run hc mm dg,mul_zero])
  obtain ⟨u,a,rfl⟩ := PairBReal.restore_left hf hh
  obtain ⟨b,c,d,e,rfl⟩ := PairBReal.restore_right hc hi
  have hfg := (V p).add_mem ((V p).add_mem low
    (PairBReal.absorb (PairBReal.left_mem p u) (PairBReal.right_mem p b c d) a e))
      (PairBReal.recorded p u b c d)
  have hm : G-PairBReal.completed (PairBReal.record p u b c d) ∈ V p := by simpa using hfg
  have fits : PairBReal.Fits (PairBReal.record p u b c d) G D := ⟨hm,hz⟩
  have eq : PairBReal.solveBase G D = p := congrArg Prod.fst fits.unique.2
  rw [eq]

lemma Stage.prefixC (h : Stage .C A W Y) (hg : G ∈ Y) (hd : D ∈ W)
    (mg : Head 24 G) (md : Head 8 D) : W = V (PairCReal.solveBase G D) := by
  obtain ⟨b,H₀,run⟩ := h.tower
  have ho := h.four.cut run.cap (by decide) hd (by rw [md.degree];decide)
  have he : b = 0 := by
    have eq := tilt8 run ho md.monic md.degree
    rw [md.prev (by decide)] at eq
    linarith
  subst b
  obtain ⟨p,rfl,rfl⟩ := via_eq run h.four
  have hz : D-H p ∈ E :=
    high_rep grow_E.cap ho (by rw [md.degree];decide) md.monic (H_head p).monic
  obtain ⟨f,hf,g,hg',mf,mm,df,dg,low⟩ :=
    h.five.represent h.cap4 (by decide) hg mg.monic mg.degree
  have hh := head_of_tilt mf df (by decide) (by rw [tilt12 run h.four hf mf df,mul_zero])
  have hi := head_of_tilt mm dg (by decide) (by rw [tilt12 run h.four hg' mm dg,mul_zero])
  obtain ⟨u,a,rfl⟩ := PairCReal.restore12 hf hh
  obtain ⟨v,b,rfl⟩ := PairCReal.restore12 hg' hi
  obtain ⟨y,rfl,_,hy⟩ := PairCReal.recorded u v p
  have hfg := (V y.1).add_mem ((V y.1).add_mem low (PairCReal.absorb u v y.1 a b)) hy
  have fits : PairCReal.Fits y G D := ⟨by simpa using hfg,hz⟩
  have eq : PairCReal.solveBase G D = y.1 := congrArg Prod.fst fits.unique.2
  rw [eq]

theorem Stage.prefix (h : Stage s A W Y) (hg : G ∈ Y) (hd : D ∈ W)
    (mg : Head s.m G) (md : Head s.n D) : W = V (s.prefix G D) := by
  cases s
  · exact h.prefixB hg hd mg md
  exact h.prefixC hg hd mg md

end
end MultiplicationBudget.BCScalar
