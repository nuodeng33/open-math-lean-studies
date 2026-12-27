module

public import PolygonXC.Tangent

/-! Exact width tradeoffs for finite menus, including strict competition at positive accuracy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary
open StructureCompetition Set

variable {n m j k r : ℕ} {C : ℝ}

/-- One uniform width that works for all row counts and all bounded
nonnegative matrices of real rank at most three with the indicated column count. -/
def Universal (m r j : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin m) ℝ,
    (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) → A.rank ≤ 3 → menuValue A r j = 0

theorem sufficient [NeZero m] (hp : 0 < C) (hc : ChainBound C)
    (hj : 1 ≤ j) (hk : m ≤ j*k) (hr : 2 * C * Real.sqrt k + 5 ≤ r) :
    Universal m r j := by
  intro n hn A ha hl
  let _ : NeZero n := ⟨hn.ne'⟩
  exact upper (planar_of_rank (fun i l => (ha i l).1) hl)
    (fun i l => (ha i l).2.trans (by norm_num)) hp hc hj hk hr

theorem tangent_lower [NeZero n] (t : Fin n → ℝ) (ht : AlgebraicIndependent ℚ t)
    (hj : 1 ≤ j) (h : menuValue (tangent t) r j = 0) : 4*n ≤ j*(r+3)^2 := by
  classical
  obtain ⟨σ,hσ⟩ := assigned t hj h
  have h₁ (z : Fin j) :
      4 * (Finset.univ.filter (fun i => σ i = z)).card ≤ (r+3)^2 := by
    obtain ⟨f,hf,hw⟩ := hσ z
    exact distance_lower_four _ (ht.comp f hf) hw
  have hz := Finset.sum_le_sum (s := Finset.univ) fun z _ => h₁ z
  rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter] at hz
  simpa using hz

theorem necessary [NeZero m] (hj : 1 ≤ j) (h : Universal m r j) :
    4*m ≤ j*(r+3)^2 := by
  obtain ⟨t,ht⟩ := independent_exists m
  exact tangent_lower t ht hj (h m (NeZero.pos m) (tangent t) (tangent_bounds t) (tangent_rank t))

theorem each_column [NeZero m] (A : Fin n → Fin m → ℝ)
    (ha : ∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) (hr : 1 ≤ r) : menuValue A r m = 0 := by
  classical
  let u : Fin r := ⟨0,hr⟩
  let D (l : Fin m) : Dict n r := fun i _ => ⟨A i l, ha i l⟩
  let a : Coef r := fun k => if k = u then ⟨1, by constructor <;> norm_num⟩
    else ⟨0, by constructor <;> norm_num⟩
  rw [menuValue_zero_iff _ _ (NeZero.pos m),outputs_mem]
  refine ⟨D,id,fun _ => a,?_⟩
  intro l
  funext i
  unfold readout
  rw [Finset.sum_eq_single u]
  · simp [a,D,columns]
  · intro k _ hne
    simp [a,hne]
  · simp

theorem menu_close [NeZero m] (A B : Fin n → Fin m → ℝ) (r : ℕ) (hj : 1 ≤ j) :
    menuValue A r j ≤ menuValue B r j + dist (columns A) (columns B) := by
  rw [menuValue_eq A r hj, menuValue_eq B r hj]
  exact Metric.infDist_le_infDist_add_dist

theorem menu_pos [NeZero n] (t : Fin n → ℝ) (ht : AlgebraicIndependent ℚ t)
    (hj : 1 ≤ j) (hr : j*(r+3)^2 < 4*n) : 0 < menuValue (tangent t) r j := by
  have h₀ : 0 ≤ menuValue (tangent t) r j := by
    exact (Metric.infDist_nonneg : 0 ≤ Metric.infDist (columns (tangent t))
      (outputs n n r j)).trans_eq (menuValue_eq (tangent t) r hj).symm
  exact lt_of_le_of_ne h₀ (fun he => hr.not_ge (tangent_lower t ht hj he.symm))

end PolygonXC.Dictionary
