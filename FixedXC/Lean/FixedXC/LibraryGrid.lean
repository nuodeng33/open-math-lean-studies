module

public import FixedXC.MenuProfile
public import Mathlib.Data.Fin.Tuple.Basic

/-! A finite net of directions with downward rounding on the coefficient cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary

namespace Library.Rounding

variable {n d t : ℕ}

/-- Store a maximal position and a mesh index for each other coordinate. -/
abbrev Key (d t : ℕ) := Fin (d+1) × (Fin d → Fin (t+1))

def weights (p : Key d t) : Fin (d+1) → ℝ :=
  p.1.insertNth 1 (fun k => ((p.2 k).val : ℝ) / t)

theorem weights_nn (p : Key d t) (k : Fin (d+1)) : 0 ≤ weights p k := by
  by_cases he : k = p.1
  · rw [he,weights,Fin.insertNth_apply_same]
    exact zero_le_one
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
  rw [weights,Fin.insertNth_apply_succAbove]
  positivity

theorem round (ht : 0 < t) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ∃ b : Fin (t+1), (b.val : ℝ) / t ≤ y ∧ y - b.val / (t : ℝ) ≤ 1/(t : ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have hh : ⌊y*t⌋₊ ≤ t :=
    (Nat.floor_mono (mul_le_of_le_one_left hp.le hy')).trans_eq (Nat.floor_natCast t)
  refine ⟨⟨_,Nat.lt_succ_of_le hh⟩,(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hy hp.le)),?_⟩
  change y - (⌊y*t⌋₊:ℝ) / t ≤ 1/(t:ℝ)
  rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hp,add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem rounded (ht : 0 < t) (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∃ (p : Key d t) (b : ℝ), (0 ≤ b ∧ b ≤ 1) ∧
      ∀ i, b * weights p i ≤ a i ∧ a i - b * weights p i ≤ 1/(t:ℝ) := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  have hm (k) := hi k (Finset.mem_univ _)
  rcases (ha i).1.eq_or_lt with he|hp
  · refine ⟨(i,fun _ => 0),0,⟨le_rfl,zero_le_one⟩,fun k => ?_⟩
    rw [zero_mul,(le_antisymm ((hm k).trans_eq he.symm) (ha k).1),sub_zero]
    exact ⟨le_rfl,by positivity⟩
  choose u hu hu' using fun k => round ht (a k / a i) (div_nonneg (ha k).1 hp.le)
    ((div_le_one hp).mpr (hm k))
  refine ⟨(i,fun l => u (i.succAbove l)),a i,ha i,fun k => ?_⟩
  by_cases hk : k = i
  · simp only [hk,weights,Fin.insertNth_apply_same,mul_one,sub_self,le_refl,true_and]
    positivity
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
  simp only [weights,Fin.insertNth_apply_succAbove]
  generalize i.succAbove l = k
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (hu k)
  calc
    _ = a i * (a k / a i - ((u k).val : ℝ) / t) := by rw [mul_sub,mul_div_cancel₀ _ hp.ne']
    _ ≤ a i * (1/(t:ℝ)) := mul_le_mul_of_nonneg_left (hu' k) hp.le
    _ ≤ 1/(t:ℝ) := mul_le_of_le_one_left (by positivity) (ha i).2

end Library.Rounding

end FixedXC
