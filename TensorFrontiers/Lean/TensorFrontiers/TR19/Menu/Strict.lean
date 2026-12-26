module

public import TensorFrontiers.TR19.Menu.Attainment
public import TensorFrontiers.TR19.Menu.Avoidance
public import TensorFrontiers.TR19.Menu.Infinite

/-!
# A strict finite-menu gap

An optimal tuple exists by compactness. Rotating one mode of an extremal
target avoids all the directions of that tuple, which makes its best
line distance strictly larger than the unlimited error.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open StructureCompetition
open scoped RealInnerProductSpace

variable {d : ℕ} (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (hbig : ∃ i, 2 ≤ n i)

include hn hbig

theorem W_inf_lt_menuErr (D : Finset (Direction n)) (hD : D.Nonempty) :
    W_inf (S n) (K n) < menuErr (S n) (K n) D hD := by
  classical
  let F := D.image (fun x => x.val)
  have hu : ∀ x ∈ F, unitInputs n x := by
    intro x hx
    obtain ⟨y,-,rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  obtain ⟨A,hA,ha⟩ := Avoidance.finite n hn hbig F hu
  let T : Space n := WithLp.toLp 2 A
  have hT : T ∈ K n := (mem_K n T).mpr hA.1
  apply lt_of_lt_of_le _ (menuPointErr_le_menuErr (S n) (K_compact n) D hD hT)
  rw [W_inf_eq n hn, menuPointErr, Finset.lt_inf'_iff]
  intro x hx
  have hlt : |contract n T.ofLp x.val| < tau n :=
    ha _ (Finset.mem_image_of_mem _ hx)
  have hs : tau n ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
    ((abs_of_pos (tau_pos n hn)).trans_le (tau_le_one n hn))
  rw [strategy_error n hT, inner_atom]
  apply Real.sqrt_lt_sqrt (sub_nonneg.mpr hs)
  exact sub_lt_sub_left (sq_lt_sq.mpr (hlt.trans_le (le_abs_self _))) _

/-- No fixed positive finite budget reaches the unlimited error when a mode
has dimension at least two. Compact attainment is essential in passing
from each menu to the infimum over menus. -/
theorem W_inf_lt_W (j : ℕ) (hj : 1 ≤ j) : W_inf (S n) (K n) < W (S n) (K n) j := by
  obtain ⟨D,hD,-,heq⟩ := W_attained n hn j hj
  exact (W_inf_lt_menuErr n hn hbig D hD).trans_eq heq

theorem strict (j : ℕ) (hj : 1 ≤ j) :
    Real.sqrt (1 - tau n ^ 2) < W (S n) (K n) j := by
  rw [← W_inf_eq n hn]
  exact W_inf_lt_W n hn hbig j hj

end TensorFrontiers.TR19.Menu
