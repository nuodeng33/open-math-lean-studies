module

public import RankCompetition.NR01.ShadowShortBlock

/-!
# The middle of a three-vertex block reaches its antipode
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {p : Fin r}

theorem axis_midpoint (g : F.Gate U t a (a+1+1+1)) (h : F.Push U t (a+1+1) y) :
    root (a+1+1) + root y = 0 := by
  have he := equation ((root_inj _).ne g.diff.symm) (F.push_det g h)
  have h1 : root a - spin n * root a ≠ 0 := sub_ne_zero.mpr (by
    rw [← step]
    exact (root_inj n).ne (cyclic_step F.size a).1)
  have h2 : 1 - spin n ^ 2 ≠ 0 := by
    intro e
    apply (cyclic_step F.size a).2
    apply root_inj n
    rw [step,step,← mul_assoc,← pow_two,← sub_eq_zero.mp e,one_mul]
  have hz : spin n ≠ 0 := Complex.exp_ne_zero _
  apply (mul_eq_zero.mp (show (spin n * (root a - spin n * root a) * (1 - spin n^2)) *
      (root (a+1+1) + root y) = 0 by
    rw [step (a+1+1),step (a+1),step a] at he
    rw [step,step]
    linear_combination -he)).resolve_left
  exact mul_ne_zero (mul_ne_zero hz h1) h2

omit [NeZero n] in
theorem opposite_value (ho : root i + root j = 0) (a : Fin n) :
    slack n a i + slack n a j = 2 * Real.cos (theta n) := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show half n ≠ 0 from Complex.exp_ne_zero _)
  rw [antipodal_sum ho a,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,
    Complex.cos,neg_mul,Complex.exp_neg]
  rw [← half_sq]
  unfold half
  have h := Complex.exp_ne_zero ((theta n:ℂ)*Complex.I)
  field_simp
  ring

theorem strict_midpoint (hn : 35 ≤ n) (g : F.Gate U t a (a+1+1+1))
    (h : F.Push U t (a+1+1) y) (hp : p ∉ F.A (a+1+1)) (hpu : p ∈ U) :
    F.H (a+1+1) p < F.H y p := by
  obtain ⟨c,hc,hsc⟩ := F.push_scales g h
  have hs : slack n a y = c * slack n a (a+1+1) := by
    rw [F.transfer_slack g h hsc (g.left.trans (erase_subset _ _))]
    have hzero : F.U a t = 0 := by
      by_contra hz
      exact notMem_erase _ _ (g.left (F.mem_B.mpr hz))
    rw [hzero,zero_mul,add_zero]
  have hval := opposite_value (F.axis_midpoint g h) a
  have ht : 0 < Real.cos (3*theta n) := by
    have hpi := full_turn (n := n) (by omega)
    have hp' := positive_step (n := n) (by omega)
    have hb : (35:ℝ) ≤ n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right hb hp'.le
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hh : 1 < c := by
    by_contra! he
    have hw := mul_le_mul_of_nonneg_right he ((upper n F.size).nonneg a (a+1+1))
    rw [← hs,one_mul] at hw
    rw [next_slack] at hval hw
    linarith
  have hne : p ≠ t := fun e => hp (e.symm ▸ g.fixed _ h.src)
  rw [hsc _ hpu hne]
  exact lt_mul_of_one_lt_left ((F.nonneg _ _).lt_of_ne (fun e => hp (mem_active.mpr e.symm))) hh

end Joint

end RankCompetition.NR01.Odd.Cubic
