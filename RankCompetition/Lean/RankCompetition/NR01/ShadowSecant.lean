module

public import RankCompetition.NR01.ShadowCubic

/-!
# Extracting side incidences from slack values
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Real

def half (n : ℕ) := Complex.exp ((theta n : ℂ) * Complex.I)

theorem half_sq : (half n)^2 = spin n := by
  rw [half,pow_two,← Complex.exp_add,spin]
  unfold theta
  push_cast
  congr 1
  ring

theorem add_root [NeZero n] (i j : Fin n) : root (i+j) = root i * root j := by
  rw [root_power,root_power,root_power,← pow_add,Fin.val_add]
  let z := spin n
  have hz : z ^ n = 1 := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
  change z ^ ((i.val+j.val) % n) = z ^ (i.val+j.val)
  calc
    _ = z ^ ((i.val+j.val) % n) * (z ^ n) ^ ((i.val+j.val) / n) := by
      rw [hz,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem succ_eq [NeZero n] (i : Fin n) : Pair.succIndex i = i+1 := by
  by_cases he : n = 1
  · subst n
    exact Subsingleton.elim _ _
  have hn : 1 < n := by have := NeZero.ne n; omega
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hn]
  unfold Pair.succIndex
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [show i.val+1 = n by omega,Nat.mod_self]

theorem step [NeZero n] (i : Fin n) : root (i+1) = spin n * root i := by
  rw [← succ_eq,spin_step]

theorem nz (i : Fin n) : root i ≠ 0 := nonzero (Nat.zero_lt_of_lt i.isLt) (is_root i)

theorem twist_ne (hn : 3 ≤ n) : 1 + spin n ≠ 0 := by
  intro h
  have he : spin n = -1 := by linear_combination h
  have hζ : IsPrimitiveRoot (spin n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have := hζ.dvd_of_pow_eq_one 2 (by rw [he]; norm_num)
  have := Nat.le_of_dvd (by decide : 0 < 2) this
  omega

theorem precise (i x : Fin n) :
    -2 * half n * root i * root x * (slack n i x : ℂ) =
      (root x - root i) * (root x - spin n * root i) := by
  have hc (t : ℝ) : (cos t : ℂ) =
      (Complex.exp ((t : ℂ) * Complex.I) + (Complex.exp ((t : ℂ) * Complex.I))⁻¹) / 2 := by
    rw [Complex.ofReal_cos,Complex.cos,neg_mul,Complex.exp_neg]
  have h : slack n i x = cos (theta n) - cos (ray i + theta n - ray x) := by
    unfold slack entry ray
    push_cast
    congr 2
    ring
  have ht : Complex.exp (((ray i + theta n - ray x : ℝ) : ℂ) * Complex.I) =
      root i * half n / root x := by
    push_cast
    rw [sub_mul,add_mul,Complex.exp_sub,Complex.exp_add]
    rfl
  rw [h,Complex.ofReal_sub,hc,hc,ht,← half_sq]
  change -2 * half n * root i * root x * ((half n + (half n)⁻¹)/2 - _) = _
  have hne : half n ≠ 0 := Complex.exp_ne_zero _
  have hni := nz i
  have hnx := nz x
  field_simp
  ring

theorem slack_lines {i j x y : Fin n}
    (hne : x ≠ y) (h : slack n i x * slack n j y = slack n j x * slack n i y) :
    chordDet (root i) (spin n * root i) (root j) (spin n * root j) (root x) (root y) = 0 := by
  have h' : ((root x - root i) * (root x - spin n * root i)) *
      ((root y - root j) * (root y - spin n * root j)) =
      ((root x - root j) * (root x - spin n * root j)) *
      ((root y - root i) * (root y - spin n * root i)) := by
    rw [← precise,← precise,← precise,← precise]
    have hℂ := congrArg Complex.ofReal h
    rw [Complex.ofReal_mul,Complex.ofReal_mul] at hℂ
    linear_combination 4 * (half n)^2 * root i * root j * root x * root y * hℂ
  apply (mul_eq_zero.mp (show (root y - root x) *
    chordDet (root i) (spin n * root i) (root j) (spin n * root j) (root x) (root y) = 0 by
      unfold chordDet
      linear_combination h')).resolve_left
  exact sub_ne_zero.mpr ((root_inj n).ne hne.symm)

theorem slack_equal {i x y : Fin n} (hne : x ≠ y) (h : slack n i x = slack n i y) :
    root x * root y = spin n * (root i)^2 := by
  have he := precise i x
  rw [h] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (root x - root y) *
    (root x * root y - spin n * (root i)^2) = 0 by
      linear_combination -root y * he + root x * precise i y)).resolve_left
  exact sub_ne_zero.mpr ((root_inj n).ne hne)

end RankCompetition.NR01.Odd.Cubic
