module

public import RA18.SparseIndexSingle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two necessary inequalities for a tight single exchange. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {Q : Chart ι r} {g : ℝ} {u : Fin r → ℝ} {v : Q.J → ℝ}

namespace Chart

theorem outside_cost (Q : Chart ι r) (x : Fin r → ℝ) :
    cost Q.A Q.w x = sq x + ∑ j : Q.J, Q.e j * ((Q.A *ᵥ x) j.val)^2 := by
  rw [cost,← Positive.budget_sum (fun a => Q.w a * ((Q.A *ᵥ x) a)^2) Q.lead]
  exact congrArg (fun z => z + ∑ j : Q.J, Q.e j * ((Q.A *ᵥ x) j.val)^2)
    (sum_congr rfl fun i _ => Q.scaled_sq x i)

theorem kept (Q : Chart ι r) (i : Fin r) {a x : Fin r → ℝ} (hi : a i = 0)
    (hx : ∀ k, k ≠ i → x k = Q.d k * a k) :
    ∑ b ∈ Q.I.erase (Q.lead i).val, ((Q.A *ᵥ x) b)^2 = ∑ k, Q.d k*(a k)^2 := by
  have he := Fintype.sum_equiv Q.lead
    (fun k => ((Q.A *ᵥ x) (Q.lead k))^2) (fun j => ((Q.A *ᵥ x) j.val)^2) (fun _ => rfl)
  have hs := he.trans (sum_attach Q.I (fun j => ((Q.A *ᵥ x) j)^2))
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (Q.lead i).property] at hs
  rw [← add_right_cancel hs,← sum_erase_add (f := fun k => Q.d k*(a k)^2) _ (mem_univ i),
    hi,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  refine sum_congr rfl fun k hk => ?_
  apply mul_left_cancel₀ (Q.d_pos k).ne'
  rw [Q.scaled_sq,hx k (mem_erase.mp hk).1]
  ring

theorem single_test {i : Fin r} {l : Q.J}
    (h : Wins Q.A Q.w (insert l.val (Q.I.erase (Q.lead i).val)))
    {a x : Fin r → ℝ} (hi : a i = 0) (hx : ∀ k, k ≠ i → x k = Q.d k * a k) :
    cost Q.A Q.w x ≤ ((Q.A *ᵥ x) l.val)^2 + ∑ k, Q.d k*(a k)^2 := by
  have he := h x
  have hn : l.val ∉ Q.I.erase (Q.lead i).val := fun hh =>
    mem_compl.mp l.property (mem_of_mem_erase hh)
  rw [sum_insert hn,Q.kept i hi hx] at he
  exact he

theorem entry_bound {i : Fin r} {l : Q.J}
    (h : Wins Q.A Q.w (insert l.val (Q.I.erase (Q.lead i).val))) :
    1 ≤ (Q.T i l)^2 := by
  let x : Fin r → ℝ := Pi.single i 1
  have he : cost Q.A Q.w x ≤ ((Q.A *ᵥ x) l.val)^2 := by
    have hu := single_test h (a := 0) (x := x) rfl (fun k hk => by simp [x,hk])
    simpa using hu
  have hl := single_le_sum (f := fun j : Q.J => Q.e j*((Q.A *ᵥ x) j.val)^2)
    (fun j _ => mul_nonneg (Q.e_pos j).le (sq_nonneg _)) (mem_univ l)
  rw [Q.outside_cost,show sq x = 1 by simp [x,sq,Pi.single_apply]] at he
  have hh : Q.T i l = (Q.Tᵀ *ᵥ x) l := (congrFun (mulVec_single_one Q.Tᵀ i) l).symm
  rw [hh,Q.outside_eval,mul_pow,Real.sq_sqrt (sub_pos.mpr (Q.e_lt l)).le]
  linarith only [he,hl]

end Chart

theorem Normal.other_bound (h : Normal Q g u v) {i : Fin r} {j l : Q.J} (hj : j ≠ l)
    (ht : Wins Q.A Q.w (insert l.val (Q.I.erase (Q.lead i).val)))
    {a x : Fin r → ℝ} (hi : a i = 0) (hx : ∀ k, k ≠ i → x k = Q.d k * a k)
    (hu : u ⬝ᵥ x = 0) :
    ((Q.A *ᵥ x) j.val)^2 ≤ ∑ k, Q.d k*(a k)^2 := by
  have hh : 0 ≥ gap Q.A Q.w Q.J x := by
    rw [Q.outside_form]
    exact sub_nonpos.mpr (h.small _ hu)
  have he := (sub_nonpos.mp hh).trans (Chart.single_test ht hi hx)
  rw [← sum_erase_add _ _ l.property] at he
  have hl := single_le_sum (f := fun j => ((Q.A *ᵥ x) j)^2)
    (fun j _ => sq_nonneg _) (mem_erase.mpr ⟨fun hh => hj (Subtype.ext hh),j.property⟩)
  linarith only [he,hl]

end RA18.Weight.Index
