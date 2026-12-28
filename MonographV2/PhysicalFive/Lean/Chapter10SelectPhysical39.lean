import Chapter10SelectReadout

/-! Exact physical equations on every retained pair, including the repeated contact. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual
open Radial (arm degreeAt target)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


variable (u : Config)

theorem packed_nonzero {y v V : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : Retained u y v) (hV : Retained u y V) (hne : v ≠ V) {i : ℕ}
    (hi : i < 48) (hd : degreeAt i ≤ 24) :
    Radial.hi (chart u y v V) i = sextic u y i ∧ Radial.lo (chart u y v V) i = quintic u y i := by
  have a : root (chart u y v V) v := (markChart_positions ..).mpr (Or.inl rfl)
  have b : root (chart u y v V) V := (markChart_positions ..).mpr (Or.inr rfl)
  have h₁ := Radial.arm_row a i
  have h₂ := Radial.arm_row b i
  rw [mark_left] at h₁
  rw [mark_right] at h₂
  have e : (chart u y v V).1 8 = -1 := rfl
  rw [e,neg_one_mul,← sub_eq_add_neg] at h₁ h₂
  exact solve_line _ _ _ _ _ _ hne
    ((mark_value u hy hp hv hi hd).symm.trans h₁) ((mark_value u hy hp hV hi hd).symm.trans h₂)

theorem packed_absent (z : Marks45.Chart) (y : ℝ) {i : ℕ}
    (hi : i < 48) (hd : 24 < degreeAt i) :
    Radial.hi z i = sextic u y i ∧ Radial.lo z i = quintic u y i := by
  have h₁ : Radial.hi z i = 0 := (Radial.hi_eq z i).trans (ite_eq_right (not_le.mpr hd))
  have h₂ : Radial.lo z i = 0 :=
    (Radial.lo_eq z i).trans (ite_eq_right (not_le.mpr (lt_trans (by decide) hd)))
  rw [h₁,h₂]
  unfold degreeAt at hd
  interval_cases i <;> first | omega | exact ⟨rfl,rfl⟩ | exact ⟨(add_zero _).symm,rfl⟩

theorem packed_contact {y : ℝ} (s : HasDerivAt (u.p.curve y) u.p.s 0) (h₀ : Retained u y 0) (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) {i : ℕ}
    (hi : i < 48) (hd : degreeAt i ≤ 24) :
    Radial.hi (chart u y 0 0) i = sextic u y i ∧ Radial.lo (chart u y 0 0) i = quintic u y i := by
  have a : root (chart u y 0 0) 0 := (markChart_positions ..).mpr (Or.inl rfl)
  have e := Radial.arm_row a i
  rw [mark_left,zero_mul,add_zero] at e
  have e₀ := (mark_value u hy hp (v:=0) h₀ hi hd).symm.trans e
  rw [fittedRow,zero_mul,add_zero] at e₀
  have e₁ := (arm_contact u y i).unique (mark_jet u s hy hp hi hd)
  change Radial.hi (chart u y 0 0) i + -1 * Radial.lo (chart u y 0 0) i = _ at e₁
  exact ⟨by linarith only [e₀,e₁],e₀.symm⟩

theorem physical_39 {y v V : ℝ} (s : HasDerivAt (u.p.curve y) u.p.s 0) (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : Retained u y v) (hV : Retained u y V) (h : v ≠ V ∨ (v = 0 ∧ V = 0)) :
    model 0 (chart u y v V) = nil (cubicTarget u y) := by
  have rows (i : ℕ) (hi : i < 48) :
      Radial.hi (chart u y v V) i = sextic u y i ∧ Radial.lo (chart u y v V) i = quintic u y i := by
    rcases le_or_gt (degreeAt i) 24 with hd | hd
    · rcases h with hne | ⟨rfl,rfl⟩
      · exact packed_nonzero u hy hp hv hV hne hi hd
      exact packed_contact u s hv hy hp hi hd
    exact packed_absent u _ y hi hd
  exact readback_39 u y _ rfl (fun i hi => (rows i hi).1) (fun i hi => (rows i hi).2)


open BoxCheck.Four in
def membership (z : Roots) (I : Finset (Fin 3)) (v : ℝ) : Prop :=
  v = 0 ∨ ∃ i ∈ I, v = finitePos z i

open BoxCheck.Four Selection in
theorem selected_iff (z : Roots) (r : AtRoot z)
    (I : Finset (Fin 3)) {t : ℝ} (ht : t ≠ 0)
    (eq : u.p = assign z.x0 (finitePos z) (mask I t)) (v : ℝ) :
    Retained u z.x0 v ↔ membership z I v := by
  have hw := roots_positions z r
  have e := assign_fits r.hy r.hp (finitePos z) (mask I t)
  rw [← eq] at e
  by_cases hv : v = 0
  · subst v
    exact iff_of_true ⟨Or.inl rfl,by simpa using e.value 0 (Or.inl rfl)⟩ (Or.inl rfl)
  have test (i : Fin 3) : Retained u z.x0 (finitePos z i) ↔ i ∈ I := by
    have h := e.value (finitePos z i) (Or.inr (hw.root i))
    rw [signal_value hw] at h
    unfold Retained
    rw [h,add_eq_left,mask_iff I ht]
    exact and_iff_right (finite_listed z r i)
  constructor
  · intro h
    obtain ⟨i,he⟩ := (roots_complete z r _).mp (h.1.resolve_left hv)
    exact Or.inr ⟨i,(test i).mp (he ▸ h),he⟩
  · intro h
    obtain ⟨i,hi,e'⟩ := h.resolve_left hv
    rw [e']
    exact (test i).mpr hi

open BoxCheck.Four Selection in
theorem selected_39 (z : Roots) (r : AtRoot z) (I : Finset (Fin 3))
    {t : ℝ} (ht : t ≠ 0) (eq : u.p = assign z.x0 (finitePos z) (mask I t))
    {v V : ℝ} (hv : membership z I v) (hV : membership z I V)
    (h : v ≠ V ∨ (v = 0 ∧ V = 0)) :
    let a := chart u z.x0 v V
    model 0 a = nil (cubicTarget u z.x0) ∧
      shape 0 a = ![-1,1,0,-1] ∧ (Strict a ↔ v ≠ V) := by
  have a := (selected_iff u z r I ht eq _).mpr hv
  have b := (selected_iff u z r I ht eq _).mpr hV
  have k := assign_fits r.hy r.hp (finitePos z) (mask I t)
  rw [← eq] at k
  exact ⟨physical_39 u k.slope r.hy r.hp a b h, physical_shape u r.hy r.hp a.1 b.1 h,
    (all_guards u r.hy v V).2.2⟩

#print axioms physical_39
#print axioms selected_39
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
