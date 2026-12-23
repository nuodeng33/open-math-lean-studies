module

public import StructureCompetition.PrefixFamilies.PlaneDense

/-! The root at infinity can be chosen continuously, one ordinary coefficient at a time. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {A : Type*} [TopologicalSpace A] {s n : ℕ} {Y W : A → ℝ[X]}

def RowContinuous (Y : A → ℝ[X]) := ∀ i, Continuous fun x => (Y x).coeff i

theorem RowContinuous.add (h : RowContinuous Y) (k : RowContinuous W) :
    RowContinuous (fun x => Y x + W x) := by
  intro i
  simp only [coeff_add]
  exact (h i).add (k i)

theorem RowContinuous.sub (h : RowContinuous Y) (k : RowContinuous W) :
    RowContinuous (fun x => Y x - W x) := by
  intro i
  simp only [coeff_sub]
  exact (h i).sub (k i)

theorem RowContinuous.square (h : RowContinuous Y) :
    RowContinuous (fun x => (Y x)^2) := by
  intro i
  simp only [pow_two,coeff_mul]
  exact continuous_finsetSum _ (fun k _ => (h k.1).mul (h k.2))

theorem RowContinuous.term {c : A → ℝ} (h : Continuous c) (j : ℕ) :
    RowContinuous (fun x => C (c x)*X^j) := by
  intro i
  simp only [coeff_C_mul]
  exact h.mul continuous_const

def removeLeading (s n : ℕ) (W Y : ℝ[X]) := W-C ((W^2-Y).coeff (s+n)/2)*X^n

theorem removeLeading_spec {P Q : ℝ[X]} (mon : P.Monic) (degree : P.natDegree = s)
    (small : n < s) (cap : (P^2-Q).natDegree ≤ s+n) :
    (removeLeading s n P Q).Monic ∧ (removeLeading s n P Q).natDegree = s ∧
      ((removeLeading s n P Q)^2-Q).natDegree < s+n := by
  let u := C ((P^2-Q).coeff (s+n)/2)*X^n
  have du : u.natDegree ≤ n := (natDegree_C_mul_le ..).trans (natDegree_X_pow n).le
  have below : u.natDegree < P.natDegree := (du.trans_lt small).trans_eq degree.symm
  have bound := natDegree_mul_le.trans (Nat.add_le_add degree.le du)
  have low : (u^2).natDegree < s+n := by rw [natDegree_pow];omega
  refine ⟨mon.sub_of_left (degree_lt_degree below),
    (natDegree_sub_eq_left_of_natDegree_lt below).trans degree,?_⟩
  change ((P-u)^2-Q).natDegree < s+n
  rw [show (P-u)^2-Q = P^2-Q-P*u-P*u+u^2 by ring]
  apply lose_row (by omega)
  · have line := (natDegree_sub_le _ _).trans (max_le cap bound)
    have next := (natDegree_sub_le _ _).trans (max_le line bound)
    exact (natDegree_add_le _ _).trans (max_le next low.le)
  have top : P.coeff s = 1 := by rw [←degree,mon.coeff_natDegree]
  rw [coeff_add,coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt low,
    coeff_mul_add_eq_of_natDegree_le degree.le du,top]
  unfold u
  rw [coeff_C_mul,coeff_X_pow_self]
  ring

theorem continuous_refine (h : n ≤ s) (cy : RowContinuous Y) (cw : RowContinuous W)
    (mon : ∀ x, (W x).Monic) (degree : ∀ x, (W x).natDegree = s)
    (cap : ∀ x, ((W x)^2-Y x).natDegree < s+n) :
    ∃ V : A → ℝ[X], RowContinuous V ∧ ∀ x, RootAtInfinity s (Y x) (V x) := by
  induction n generalizing W with
  | zero => exact ⟨W,cw,fun x => ⟨mon x,degree x,cap x⟩⟩
  | succ k ih =>
    have ok (x : A) := removeLeading_spec (Q := Y x) (n := k) (mon x) (degree x)
      h (by have := cap x;omega)
    exact ih (W := fun x => removeLeading s k (W x) (Y x)) (by omega)
      (cw.sub (RowContinuous.term (((cw.square.sub cy) (s+k)).div_const 2) k))
      (fun x => (ok x).1) (fun x => (ok x).2.1) (fun x => (ok x).2.2)

theorem continuous_root (hs : 0 < s) (cy : RowContinuous Y) (mon : ∀ x, (Y x).Monic)
    (deg : ∀ x, (Y x).natDegree = 2*s) :
    ∃ V : A → ℝ[X], RowContinuous V ∧ ∀ x, RootAtInfinity s (Y x) (V x) := by
  refine continuous_refine (W:=fun _ => X^s) (n:=s) le_rfl cy (fun _ => continuous_const)
    (fun _ => monic_X_pow _) (fun _ => natDegree_X_pow _) ?_
  intro x
  have h := deg x
  have eq : ((X^s : ℝ[X])^2).natDegree = s+s := by rw [natDegree_pow,natDegree_X_pow];omega
  rw [two_mul] at h
  apply lose_row (by omega) ((natDegree_sub_le _ _).trans (max_le eq.le h.le))
  have head : (Y x).coeff (s+s) = 1 := by rw [←h,(mon x).coeff_natDegree]
  rw [coeff_sub,head,←eq,((monic_X_pow (R:=ℝ) s).pow 2).coeff_natDegree,sub_self]

end
end StructureCompetition.PrefixFamilies
