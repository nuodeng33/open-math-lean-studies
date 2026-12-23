module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Monic

/-! PREFIX-CONTACT §3. Polynomial part of the monic square root at infinity. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section

structure RootAtInfinity (s : ℕ) (Y W : ℝ[X]) : Prop where
  monic : W.Monic
  degree : W.natDegree = s
  error : (W^2-Y).natDegree < s

variable {s n : ℕ} {Y W : ℝ[X]}

lemma lose_row {p : ℝ[X]} (hn : 0 < n) (cap : p.natDegree ≤ n)
    (zero : p.coeff n = 0) : p.natDegree < n := by
  by_contra! h
  have eq := le_antisymm cap h
  have nz : p ≠ 0 := by intro e;rw [e,natDegree_zero] at eq;omega
  apply leadingCoeff_ne_zero.mpr nz
  rw [←coeff_natDegree,eq,zero]

lemma remove_row (mon : W.Monic) (degree : W.natDegree = s) (small : n < s)
    (cap : (W^2-Y).natDegree ≤ s+n) :
    ∃ V : ℝ[X], V.Monic ∧ V.natDegree = s ∧ (V^2-Y).natDegree < s+n := by
  let u := C ((W^2-Y).coeff (s+n)/2)*X^n
  have du : u.natDegree ≤ n := (natDegree_C_mul_le ..).trans (natDegree_X_pow n).le
  have below : u.natDegree < W.natDegree := (du.trans_lt small).trans_eq degree.symm
  have le := natDegree_mul_le.trans (Nat.add_le_add degree.le du)
  have hlow : (u^2).natDegree < s+n := by rw [natDegree_pow];omega
  refine ⟨W-u,mon.sub_of_left (degree_lt_degree below),
    (natDegree_sub_eq_left_of_natDegree_lt below).trans degree,?_⟩
  rw [show (W-u)^2-Y = W^2-Y-W*u-W*u+u^2 by ring]
  apply lose_row (by omega)
  · have v := (natDegree_sub_le _ _).trans (max_le cap le)
    have a := (natDegree_sub_le _ _).trans (max_le v le)
    exact (natDegree_add_le _ _).trans (max_le a hlow.le)
  have top : W.coeff s = 1 := by rw [←degree,mon.coeff_natDegree]
  rw [coeff_add,coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt hlow,
    coeff_mul_add_eq_of_natDegree_le degree.le du,top]
  unfold u
  rw [coeff_C_mul,coeff_X_pow_self]
  ring

theorem refine_square (h : n ≤ s) (mon : W.Monic) (degree : W.natDegree = s)
    (cap : (W^2-Y).natDegree < s+n) : ∃ V, RootAtInfinity s Y V := by
  induction n generalizing W with
  | zero => exact ⟨W,mon,degree,cap⟩
  | succ k ih =>
    obtain ⟨V,m,d,c⟩ := remove_row (n := k) (Y := Y) mon degree h (by omega)
    exact ih (by omega) m d c

theorem root_exists (hs : 0 < s) (mon : Y.Monic) (degree : Y.natDegree = 2*s) :
    ∃ W, RootAtInfinity s Y W := by
  refine refine_square (n := s) le_rfl (monic_X_pow s) (natDegree_X_pow s) ?_
  have eq : ((X^s : ℝ[X])^2).natDegree = s+s := by rw [natDegree_pow,natDegree_X_pow];omega
  rw [two_mul] at degree
  apply lose_row (by omega) ((natDegree_sub_le _ _).trans (max_le eq.le degree.le))
  have h : Y.coeff (s+s) = 1 := by rw [←degree,mon.coeff_natDegree]
  rw [coeff_sub,h,←eq,((monic_X_pow (R := ℝ) s).pow 2).coeff_natDegree,sub_self]

theorem equal_head_sum {V : ℝ[X]} (m : W.Monic) (d : W.natDegree = s)
    (m' : V.Monic) (d' : V.natDegree = s) :
    (W+V).natDegree = s ∧ W+V ≠ 0 := by
  have hw : W.coeff s = 1 := by rw [←d,m.coeff_natDegree]
  have hv : V.coeff s = 1 := by rw [←d',m'.coeff_natDegree]
  have ne : (W+V).coeff s ≠ 0 := by rw [coeff_add,hw,hv];norm_num
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_add_le ..).trans
    (max_le d.le d'.le)) ne,fun eq => ne (by rw [eq,coeff_zero])⟩

theorem RootAtInfinity.unique {V : ℝ[X]} (a : RootAtInfinity s Y W)
    (b : RootAtInfinity s Y V) : W = V := by
  obtain ⟨hd,ne⟩ := equal_head_sum a.monic a.degree b.monic b.degree
  by_contra h
  have cap := (natDegree_sub_le _ _).trans_lt (max_lt a.error b.error)
  rw [show W^2-Y-(V^2-Y) = (W-V)*(W+V) by ring,natDegree_mul (sub_ne_zero.mpr h) ne,hd] at cap
  omega

end
end StructureCompetition.PrefixFamilies
