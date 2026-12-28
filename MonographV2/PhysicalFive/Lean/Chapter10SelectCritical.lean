import Chapter10SelectPhysical39

/-! The mixed criticality survives selection. The derivative is taken in the
original chart and all 39 output entries are stationary. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual
open Radial (degreeAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

private theorem two_values (a b f g v w d : ℝ) (hw : v ≠ w)
    (h₁ : g + v*(f-g) = a + v*(b-a) + d)
    (h₂ : g + w*(f-g) = a + w*(b-a)) :
    f = b + (w-1)*(d/(w-v)) ∧ g = a + w*(d/(w-v)) := by
  have e : d/(w-v) = (b-a)-(f-g) := by
    apply (div_eq_iff (sub_ne_zero.mpr hw.symm)).mpr
    linear_combination h₂ - h₁
  rw [e]
  constructor <;> linear_combination h₂

variable (u : Config)

theorem packed_stationary {y w : ℝ} (s : HasDerivAt (u.p.curve y) u.p.s 0)
    (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) (h₀ : Retained u y 0)
    (hw : Retained u y w) (hn : w ≠ 0) {i : ℕ} (hi : i < 48) :
    HasDerivAt (fun v => Radial.hi (chart u y v w) i) 0 0 ∧
    HasDerivAt (fun v => Radial.lo (chart u y v w) i) 0 0 := by
  by_cases hd : degreeAt i ≤ 24
  · let d := fun v => rowMark u y i v - fittedRow u y i v
    have hz : d 0 = 0 := sub_eq_zero.mpr (mark_value u hy hp h₀ hi hd)
    have dd : HasDerivAt d 0 0 := by
      have h := (mark_jet u s hy hp hi hd).sub (fitted_jet u y i)
      rw [sub_self] at h
      exact h
    have dl : HasDerivAt (fun v => d v/(w-v)) 0 0 := by
      have h := dd.div ((hasDerivAt_id' (0:ℝ)).const_sub w) (by simpa using hn)
      simp [hz] at h
      exact h
    have near : ∀ᶠ v in 𝓝 (0:ℝ), v ≠ w := isOpen_ne.mem_nhds hn.symm
    have H : ∀ᶠ v in 𝓝 (0:ℝ),
        Radial.hi (chart u y v w) i = sextic u y i + (w-1)*(d v/(w-v)) ∧
        Radial.lo (chart u y v w) i = quintic u y i + w*(d v/(w-v)) := by
      filter_upwards [near] with v hv
      have a : root (chart u y v w) v := (markChart_positions ..).mpr (Or.inl rfl)
      have b : root (chart u y v w) w := (markChart_positions ..).mpr (Or.inr rfl)
      have h₁ := Radial.arm_row a i
      have h₂ := Radial.arm_row b i
      rw [mark_left] at h₁
      rw [mark_right] at h₂
      have e : (chart u y v w).1 8 = -1 := rfl
      rw [e,neg_one_mul,← sub_eq_add_neg] at h₁ h₂
      exact two_values (quintic u y i) (sextic u y i) (Radial.hi (chart u y v w) i)
        (Radial.lo (chart u y v w) i) v w (d v) hv
        (h₁.symm.trans (show rowMark u y i v = fittedRow u y i v + d v
          from (add_sub_cancel _ _).symm))
        (h₂.symm.trans (mark_value u hy hp hw hi hd))
    constructor
    · have h := (dl.const_mul (w-1)).const_add (sextic u y i)
      rw [mul_zero] at h
      exact h.congr_of_eventuallyEq (H.mono (fun _ e => e.1))
    · have h := (dl.const_mul w).const_add (quintic u y i)
      rw [mul_zero] at h
      exact h.congr_of_eventuallyEq (H.mono (fun _ e => e.2))
  · have e (v : ℝ) := packed_absent u (chart u y v w) y hi (lt_of_not_ge hd)
    exact ⟨(hasDerivAt_const (0:ℝ) (sextic u y i)).congr_of_eventuallyEq
        (Eventually.of_forall fun v => (e v).1),
      (hasDerivAt_const (0:ℝ) (quintic u y i)).congr_of_eventuallyEq
        (Eventually.of_forall fun v => (e v).2)⟩

theorem output_stationary {y w : ℝ} (s : HasDerivAt (u.p.curve y) u.p.s 0)
    (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) (h₀ : Retained u y 0)
    (hw : Retained u y w) (hn : w ≠ 0) :
    HasDerivAt (fun v => model 0 (chart u y v w)) 0 0 := by
  rw [hasDerivAt_pi]
  intro j
  let n := Radial.address (slot j)
  have hn' : n < 48 := by
    obtain ⟨_,b,_⟩ := slot_bounds j
    unfold n Radial.address
    omega
  let A : ℕ → ℝ → ℝ := fun i v =>
    Radial.trim 24 (Radial.hi (chart u y v w)) i *
    Radial.trim 20 (Radial.lo (chart u y v w)) (n-i)
  have da (i : ℕ) (h : i ∈ Finset.range (n+1)) : HasDerivAt (A i) 0 0 := by
    have m := Finset.mem_range.mp h
    have a := (packed_stationary u s hy hp h₀ hw hn (i:=i) (by omega)).1
    have b := (packed_stationary u s hy hp h₀ hw hn (i:=n-i) (by omega)).2
    by_cases l : degreeAt i ≤ 24
    · by_cases r : degreeAt (n-i) ≤ 20
      · have h := a.mul b
        simp only [zero_mul,mul_zero,add_zero] at h
        simp only [A,Radial.trim,l,r,↓reduceIte]
        exact h
      · simpa [A,Radial.trim,r] using hasDerivAt_const (0:ℝ) (0:ℝ)
    · simpa [A,Radial.trim,l] using hasDerivAt_const (0:ℝ) (0:ℝ)
  have ds := HasDerivAt.fun_sum (A:=A) (A':=fun _ => (0:ℝ)) da
  rw [Finset.sum_const_zero] at ds
  have e (v : ℝ) := (Radial.packed_model (chart u y v w) j).trans
    (Radial.target_eq (chart u y v w) (Radial.address (slot j)))
  simp_rw [e]
  exact ds.add_const ((frame u) 9 * Radial.rowT (frame u) n + (frame u) 10 * Radial.rowH (frame u) n)

#print axioms output_stationary
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
