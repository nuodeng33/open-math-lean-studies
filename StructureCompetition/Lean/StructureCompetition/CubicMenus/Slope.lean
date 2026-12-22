module

public import StructureCompetition.CubicMenus.Cost
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {b t w x y : ℝ} {p u i j : ℕ}

noncomputable def realCost (b t w : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  ((p:ℝ)+x) * (b+w*x^(-(1/t)))^t

noncomputable def costSlope (b t w : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (b+w*x^(-(1/t)))^(t-1) * (b-(p:ℝ)*w*x^(-(1/t)-1))

lemma realCost_nat (b t w : ℝ) (p u : ℕ) : realCost b t w p u = signCost b t w p u := by
  simp only [realCost,signCost,Nat.cast_add]

/-- Continuous derivative formula on u>0. -/
theorem realCost_hasDerivAt (ht : 1 ≤ t) (hb : 0 < b) (hw : 0 < w)
    (p : ℕ) (hx : 0 < x) :
    HasDerivAt (realCost b t w p) (costSlope b t w p x) x := by
  have ht' : 0 < t := by linarith
  have h := (((Real.hasDerivAt_rpow_const (p := -(1/t)) (x := x)
    (.inl hx.ne')).const_mul w).const_add b).rpow_const (.inr ht)
  have hh := ((hasDerivAt_id' x).const_add (p:ℝ)).mul h
  have hbase : 0 < b + w*x^(-(1/t)) := by positivity
  unfold realCost costSlope
  convert hh using 1
  rw [Real.rpow_sub_one hx.ne',Real.rpow_sub_one hbase.ne']
  field_simp
  ring

lemma costSlope_le_of_right_nonpos (ht : 1 ≤ t) (hb : 0 < b) (hw : 0 < w)
    (hx : 0 < x) (hxy : x ≤ y) (h : costSlope b t w p y ≤ 0) :
    costSlope b t w p x ≤ costSlope b t w p y := by
  have hy := hx.trans_le hxy
  have ht' : 0 < t := by linarith
  have hbase : 0 < b + w*y^(-(1/t)) := by positivity
  have hr : b-(p:ℝ)*w*y^(-(1/t)-1) ≤ 0 :=
    nonpos_of_mul_nonpos_right h (Real.rpow_pos_of_pos hbase _)
  have hf : b+w*y^(-(1/t)) ≤ b+w*x^(-(1/t)) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy
      (neg_nonpos.mpr (by positivity))) hw.le) _
  have hs : b-(p:ℝ)*w*x^(-(1/t)-1) ≤ b-(p:ℝ)*w*y^(-(1/t)-1) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy
      (by linarith [show 0 < 1/t by positivity])) (by positivity)) _
  unfold costSlope
  exact (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ (b + w*x^(-(1/t)))^(t-1))).trans
    (mul_le_mul_of_nonpos_right (Real.rpow_le_rpow hbase.le hf (by linarith)) hr)

/-- The mean value point for an integer step, including a step that
straddles the continuous minimum. -/
lemma signCost_step (ht : 1 ≤ t) (hb : 0 < b) (hw : 0 < w) (p : ℕ) (hi : 1 ≤ i) :
    ∃ x ∈ Set.Ioo (i:ℝ) ((i:ℝ)+1),
      costSlope b t w p x = signCost b t w p (i+1) - signCost b t w p i := by
  have hi' : 0 < (i:ℝ) := by positivity
  have hc : ContinuousOn (realCost b t w p) (Set.Icc (i:ℝ) ((i:ℝ)+1)) :=
    fun _ hx => (realCost_hasDerivAt ht hb hw p (hi'.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (realCost b t w p) (costSlope b t w p)
    (by linarith : (i:ℝ) < (i:ℝ)+1) hc
    (fun _ h => realCost_hasDerivAt ht hb hw p (hi'.trans h.1))
  rw [show (i:ℝ)+1-i = 1 by ring,div_one,
    show (i:ℝ)+1 = ((i+1:ℕ):ℝ) by push_cast; rfl,realCost_nat,realCost_nat] at he
  exact ⟨x,hx,he⟩

/-- Discrete convexity on the decreasing side, without assuming the
last integer step lies wholly on that side. -/
theorem signCost_diff (ht : 1 ≤ t) (hb : 0 < b) (hw : 0 < w)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : signCost b t w p (j+1) ≤ signCost b t w p j) :
    signCost b t w p (i+1) - signCost b t w p i ≤
      signCost b t w p (j+1) - signCost b t w p j := by
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨x,hx,hx'⟩ := signCost_step ht hb hw p hi
  obtain ⟨y,hy,hy'⟩ := signCost_step ht hb hw p (hi.trans h.le)
  have hi' : 0 < (i:ℝ) := by positivity
  have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  rw [← hx',← hy']
  exact costSlope_le_of_right_nonpos ht hb hw (hi'.trans hx.1)
    (hx.2.le.trans (hcast.trans hy.1.le)) (hy'.trans_le (sub_nonpos.mpr hj))

noncomputable def turning (b t w : ℝ) (p : ℕ) : ℝ :=
  ((p:ℝ)*w/b)^(t/(t+1))

lemma slope_neg_iff (ht : 1 ≤ t) (hb : 0 < b) (hw : 0 < w)
    (p : ℕ) (hx : 0 < x) :
    costSlope b t w p x < 0 ↔ x < turning b t w p := by
  have ht' : 0 < t := by linarith
  have hf : 0 < (b+w*x^(-(1/t)))^(t-1) := by positivity
  have he : turning b t w p ^ (1/t+1) = (p:ℝ)*w/b := by
    rw [turning,← Real.rpow_mul (by positivity),show t/(t+1)*(1/t+1) = 1 by field_simp; ring,
      Real.rpow_one]
  have hr : 0 ≤ turning b t w p := by unfold turning; positivity
  have hz (z : ℝ) : (b+w*x^(-(1/t)))^(t-1) * z < 0 ↔ z < 0 := by
    exact ⟨fun h => lt_of_not_ge fun h' => h.not_ge (mul_nonneg hf.le h'),
      fun h => mul_neg_of_pos_of_neg hf h⟩
  rw [costSlope,hz,sub_neg,
    show -(1/t)-1 = -(1/t+1) by ring,Real.rpow_neg hx.le,← div_eq_mul_inv,
    lt_div_iff₀ (by positivity),mul_comm b,
    ← Real.rpow_lt_rpow_iff hx.le hr (show 0 < 1/t+1 by positivity),
    he,lt_div_iff₀ hb]

end StructureCompetition.CubicMenus
