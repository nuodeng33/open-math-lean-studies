module

public import SignBudget.Pencil
public import SignBudget.Crest
public import SignBudget.Threshold
public import SignBudget.RootTest
public import SignBudget.Minimum

@[expose] public section

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil

open Filter Topology MvPolynomial

variable {r : ℕ} {F : Form r}

/-- The test is exact. It only evaluates univariate polynomials, a root
bound, determinants and Sturm variations at the resulting finite cutoff. -/
theorem test_iff (hr : 0 < r) (hF : ∀ z, 0 ≤ eval z F) (y : ℝ) :
    accept (pencil F) (startVec F) y = true ↔ infVal F < y := by
  have hA := pencil_nonsingular hr F
  have hK := pencil_cyclic F
  let d := boxSize F
  have hd : Odd d := box_odd F
  let B := cutoff (pencil F) (startVec F) y
  have hB : 0 < B := cutoff_pos _ _ _
  rw [accept_iff hA hK]
  constructor
  · rintro ⟨x,hx,hval⟩
    obtain ⟨z,_,ez⟩ := pencil_real (cutoff_safe hA hK (y := y) le_rfl).1 hval
    have ha := infVal_le_minObjective_div hd hF hB
    have hb := minObjective_le hd hF hB z
    apply lt_of_le_of_lt ha
    rw [div_lt_iff₀ hB,mul_comm]
    exact lt_of_le_of_lt hb (ez ▸ hx : eval z (objective d F B) < B*y)
  · intro h
    have hfit : minObjective d F B / B < y := by
      by_contra! bad
      obtain ⟨s,hs,z,hz,he,_⟩ := exists_stationary_crossing hd hF hB h bad
      have hy := pencil_value hz
      rw [he] at hy
      exact (cutoff_safe hA hK hs).2 hy
    obtain ⟨z,hz,he⟩ := exists_stationary_value hd hF hB
    rw [div_lt_iff₀ hB,mul_comm,← he] at hfit
    exact ⟨_,hfit,pencil_value hz⟩

theorem crest_inf (hF : ∀ z, 0 ≤ eval z F) :
    (crest (pencil F)).eval (infVal F) = 0 := by
  apply eval_crest_eq_zero _ (tendsto_minObjective_div (box_odd F) hF)
  intro s hs
  obtain ⟨z,hz,he⟩ := exists_stationary_value (box_odd F) hF hs
  rw [mul_div_cancel₀ _ hs.ne', ←he]
  exact pencil_value hz

/-- Explicit positive scale. This definition contains no infimum and no
minimization over real parameters. Its minimum is over a finite list of
radicals of coefficient ratios. -/
def locate (F : Form r) : ℝ :=
  selectedStrict (Fintype.card (Box F)) (fun _ => crest (pencil F))
    (accept (pencil F) (startVec F))

theorem locate_bounds (hr : 0 < r) (hF : ∀ z, 0 ≤ eval z F) (hu : 0 < infVal F) :
    infVal F ≤ locate F ∧ locate F ≤ 2 * infVal F := by
  have hL : 0 < Fintype.card (Box F) := by
    rw [card_grid]
    exact pow_pos (box_pos F) _
  apply select_strict_bounds hL hu
  · exact ⟨0,Nat.zero_le _,crest_ne_zero _,crest_natDegree_le _,crest_inf hF⟩
  · exact fun y _ hy => ((test_iff hr hF y).mp hy).le
  · exact fun y hy => (test_iff hr hF y).mpr hy

end SignBudget.Pencil
