module

public import BCScalar.Prefix

/-! PAIR-CHARTS. The fifth row is absorbed by the constant of the shorter operand before centering. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

lemma add_const (hg : g.Monic) (h : 0 < g.natDegree) (c : ℝ) :
    (g+C c).Monic ∧ (g+C c).natDegree = g.natDegree := by
  have he : (C c).natDegree < g.natDegree := by simpa using h
  have hd := natDegree_add_eq_left_of_natDegree_lt he
  refine ⟨?_,hd⟩
  rw [Monic.def,←coeff_natDegree,hd,coeff_add,hg.coeff_natDegree,
    coeff_eq_zero_of_natDegree_lt he,add_zero]

lemma centered (h : s.relation G D) (mg : G.Monic) (md : D.Monic) (dg : G.natDegree = s.m)
    (dd : D.natDegree = s.n) (he : G.nextCoeff+D.nextCoeff = 0) :
    Head s.m G ∧ Head s.n D := by
  have hb := s.bounds
  refine ⟨head_of_tilt mg dg (by omega) ?_,head_of_tilt md dd (by omega) ?_⟩
  all_goals
    cases s
    · linarith only [he,sharedB h mg md dg dd]
    linarith only [he,sharedC h mg md dg dd]

lemma Stage.exchange (h : Stage s A W Y) (hg : G ∈ Y) (dg : G.natDegree = s.m) :
    Y = addRow W G := by
  have hc := h.cap4
  obtain ⟨F,_,_,_,rfl⟩ := h.five.pivot
  exact (ABCCommon.exchange hg (by intro he;have := hc G he;have := s.bounds;omega)).symm

theorem Stage.absorb (h : Stage s A W Y) (last : Via Y s.m s.n Z) (hp : P ∈ Z)
    (mp : Head 32 P) : ∃ G ∈ Y, ∃ D ∈ W, Head s.m G ∧ Head s.n D ∧ P-G*D ∈ W := by
  have hb := s.bounds
  have hs := s.sixth
  obtain ⟨G,hG,g,hg,mG,mg,dG,dg,hP⟩ :=
    last.represent h.cap5 (by omega) hp mp.monic (mp.degree.trans hs.symm)
  have hh := h.old hg dg
  rw [h.exchange hG dG] at hP
  obtain ⟨w,hw,c,eq⟩ := splitRow hP
  let D := g+C c
  have hD : D ∈ W := W.add_mem hh (const_mem (h.four.grow h.run).unit _)
  obtain ⟨mD,d⟩ := add_const mg (by omega) c
  have dD : D.natDegree = s.n := d.trans dg
  have hw' : P-G*D ∈ W := by
    rw [show P-G*D = w by unfold D;rw [smul_eq_C_mul] at eq;linear_combination eq]
    exact hw
  have hm : P ∈ addRow W (G*D) := by
    simpa using (addRow W (G*D)).add_mem (oldRow hw') (newRow _ _)
  have he := high_prev h.cap4 hm (by rw [mp.degree];decide) mp.monic (mG.mul mD)
  rw [mp.prev (by decide),mG.nextCoeff_mul mD] at he
  obtain ⟨h₁,h₂⟩ := centered (h.relation hG hD) mG mD dG dD he.symm
  exact ⟨G,hG,D,hD,h₁,h₂,hw'⟩

end
end MultiplicationBudget.BCScalar
