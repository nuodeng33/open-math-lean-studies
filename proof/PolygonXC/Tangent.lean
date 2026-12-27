module

public import PolygonXC.Rank
public import PolygonXC.Lower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-! A bounded family of examples from tangent slacks on the parabola. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary

variable {n k j r : ℕ}

def mass (u : ℝ) := 1 + u ^ 2

theorem mass_pos (u : ℝ) : 0 < mass u := by unfold mass; positivity

def tangent (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i l => (t i - t l)^2 / (mass (t i) * mass (t l)))

theorem tangent_bounds (t : Fin n → ℝ) (i l : Fin n) :
    0 ≤ tangent t i l ∧ tangent t i l ≤ 1 := by
  simp only [tangent, Matrix.of_apply]
  have hp := mul_pos (mass_pos (t i)) (mass_pos (t l))
  refine ⟨div_nonneg (sq_nonneg _) hp.le,(div_le_one hp).mpr ?_⟩
  unfold mass
  linarith only [sq_nonneg (1 + t i * t l)]

theorem tangent_rank (t : Fin n → ℝ) : (tangent t).rank ≤ 3 := by
  let X : Matrix (Fin n) (Fin 3) ℝ := Matrix.of fun i u =>
    ![1,t i,(t i)^2] u / mass (t i)
  let Y : Matrix (Fin 3) (Fin n) ℝ := Matrix.of fun u i =>
    ![(t i)^2,-2*t i,1] u / mass (t i)
  have he : tangent t = X * Y := by
    ext i l
    simp [tangent, X, Y, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left X Y).trans (by simpa using X.rank_le_card_width)

theorem assign_width (t : Fin n → ℝ)
    (D : Dict n r) (f : Fin k → Fin n) (a : Fin k → Coef r)
    (ha : ∀ l, readout D (a l) = columns (tangent t) (f l)) :
    Width (fun i l => (t (f i) - t (f l))^2) r := by
  refine ⟨fun i b => mass (t (f i)) * (D (f i) b).val,
    fun _ _ => mul_nonneg (mass_pos _).le (D ..).property.1,?_⟩
  intro l
  refine ⟨fun b => mass (t (f l)) * (a l b).val,
    fun _ => mul_nonneg (mass_pos _).le (a ..).property.1,?_⟩
  intro i
  have he := congrFun (ha l) (f i)
  change (∑ b, (D (f i) b).val * (a l b).val) =
    (t (f i) - t (f l))^2 / (mass (t (f i)) * mass (t (f l))) at he
  dsimp only
  rw [← (eq_div_iff (mul_pos (mass_pos _) (mass_pos _)).ne').mp he,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem assigned [NeZero n] (t : Fin n → ℝ) (hj : 1 ≤ j)
    (h : menuValue (tangent t) r j = 0) :
    ∃ σ : Fin n → Fin j, ∀ z, let F := Finset.univ.filter (fun l => σ l = z)
      ∃ f : Fin F.card → Fin n, Function.Injective f ∧
        Width (fun i l => (t (f i) - t (f l))^2) r := by
  classical
  obtain ⟨D,σ,a,ha⟩ := outputs_mem.mp ((menuValue_zero_iff _ _ hj).mp h)
  refine ⟨σ,fun z => ?_⟩
  let F := Finset.univ.filter (fun l => σ l = z)
  let f : Fin F.card → Fin n := fun i => (F.equivFin.symm i).val
  refine ⟨f, Subtype.val_injective.comp F.equivFin.symm.injective,
    assign_width t (D z) f (fun l => a (f l)) ?_⟩
  intro l
  have e : σ (f l) = z := (Finset.mem_filter.mp (F.equivFin.symm l).property).2
  exact e ▸ ha (f l)

end PolygonXC.Dictionary
