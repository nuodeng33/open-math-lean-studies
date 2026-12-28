import Chapter10SelectReverse

/-! Entire central-shape fiber for every subset. No boundedness, guard or rank input. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four
open Radial (arm degreeAt Incidence)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 2500000


private theorem recover_pair {a b : ℝ} (h : a < b)
    {d g d' g' : ℝ} (ha : d+a*g = d'+a*g') (hb : d+b*g = d'+b*g')
    : d = d' ∧ g = g' := by
  have hg : g = g' := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne')
    linear_combination hb-ha
  rw [hg] at ha
  exact ⟨add_right_cancel ha,hg⟩

private theorem chart_ext (a b : Marks45.Chart) (v V : ℝ) (hv : v < V)
    (hw : a.1 = b.1) (hs : a.2.2.2.1 = b.2.2.2.1) (hp : a.2.2.2.2 = b.2.2.2.2)
    (h : interpolate a v = interpolate b v) (g : interpolate a V = interpolate b V) :
    a = b := by
  have eq (i : Fin 13) : a.2.1 i = b.2.1 i ∧ a.2.2.1 i = b.2.2.1 i :=
    recover_pair hv (congrFun h i) (congrFun g i)
  exact Prod.ext hw (Prod.ext (funext fun i => (eq i).1)
    (Prod.ext (funext fun i => (eq i).2) (Prod.ext hs hp)))

variable (u : Config)

theorem central_exhaust {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) (a : Marks45.Chart)
    (h : Incidence a (u.p.target y)) :
    Retained u y (minus a) ∧ Retained u y (plus a) ∧
      a = chart u y (minus a) (plus a) := by
  obtain ⟨vm,hm⟩ := forced_position u hy hp (recovered_mark u h
    ((position_roots h.roots.le).mpr (Or.inr rfl)))
  obtain ⟨vp,hp'⟩ := forced_position u hy hp (recovered_mark u h
    ((position_roots h.roots.le).mpr (Or.inl rfl)))
  refine ⟨vm,vp,chart_ext _ _ _ _ (position_order h.roots) (recovered_frame u h) ?_ ?_ ?_ ?_⟩
  · change _ = minus a + plus a
    rw [add_comm,position_sum]
  · change _ = minus a * plus a
    rw [mul_comm,position_product h.roots.le]
  · exact hm.trans (mark_left u _ _ _).symm
  · exact hp'.trans (mark_right u _ _ _).symm

/-- Exact iff for the original 39 coordinates. The forward direction applies
before checking either split guards, the fourth pivot, or the derivative. -/
theorem full_iff (z : Roots) (r : AtRoot z) (I : Finset (Fin 3))
    {t : ℝ} (ht : t ≠ 0) (eq : u.p = Selection.assign z.x0 (finitePos z) (Selection.mask I t))
    (a : Marks45.Chart) :
    (0 < discriminant a ∧ shape 0 a = Transition45.centralShape ∧
      model 0 a = nil (cubicTarget u z.x0)) ↔
    ∃ v V : ℝ, v < V ∧ membership z I v ∧ membership z I V ∧ a = chart u z.x0 v V := by
  constructor
  · intro ha
    rw [same_target] at ha
    have h := (Radial.incidence_iff _ _).mpr ha
    obtain ⟨hm,hp,k⟩ := central_exhaust u r.hy r.hp a h
    exact ⟨minus a,plus a,position_order h.roots,(selected_iff u z r I ht eq _).mp hm,
      (selected_iff u z r I ht eq _).mp hp,k⟩
  · rintro ⟨v,V,le,hv,hV,rfl⟩
    have h := selected_39 u z r I ht eq hv hV (Or.inl le.ne)
    exact ⟨(h.2.2.mpr le.ne).distinct,h.2.1.trans (by funext i; fin_cases i <;> rfl),h.1⟩

theorem candidate_guard (z : Roots) (r : AtRoot z) (I : Finset (Fin 3))
    {t : ℝ} (ht : t ≠ 0) (eq : u.p = Selection.assign z.x0 (finitePos z) (Selection.mask I t))
    (a : Marks45.Chart) (h : 0 < discriminant a ∧ shape 0 a = Transition45.centralShape ∧
      model 0 a = nil (cubicTarget u z.x0)) :
    a.1 0 ≠ 0 ∧ Strict a ∧ ∀ v, armGuard a v := by
  have k : a.1 0 ≠ 0 := by
    rw [same_target] at h
    exact ((Radial.incidence_iff _ _).mpr h).unscaled_nonzero u.good
  obtain ⟨v,V,le,_,_,ha⟩ := (full_iff u z r I ht eq a).mp h
  have g := all_guards u r.hy v V
  rw [ha] at k ⊢
  exact ⟨k,g.2.2.mpr le.ne,g.1⟩

#print axioms central_exhaust
#print axioms full_iff
#print axioms candidate_guard
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
