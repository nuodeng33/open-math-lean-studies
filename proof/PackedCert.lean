module
public import RankBridge

@[expose] public section
open Finset Polynomial MF25.DoubleOrbit.Chart
namespace MF25.ChapterSix.OpenRanks
variable {n m : ℕ}
theorem du_super {R : Type*} [CommRing R] (e : Term n) (x : R)
    (u : Fin m → Fin n → R) (c : Fin m → R) :
    e.du x (fun i => ∑ j, c j * u j i) = ∑ j, c j * e.du x (u j) := by
  induction e with
  | lit => simp [Term.du]
  | x => simp [Term.du]
  | param => rfl
  | add a b ha hb =>
    simp only [Term.du,ha,hb,mul_add,Finset.sum_add_distrib]
  | mul a b ha hb =>
    simp only [Term.du,ha,hb,Finset.sum_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  | pow a k ha =>
    simp only [Term.du,ha,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi; ring

theorem du_single_basis {R : Type*} [CommRing R] (e : Term n) (x : R) (u : Fin n → R) :
    e.du x u = ∑ j, e.du x (Pi.single j 1) * u j := by
  have h := du_super e x (fun j : Fin n => Pi.single j 1) u
  have hv : (fun i : Fin n => ∑ j : Fin n, u j * (Pi.single j 1 : Fin n → R) i) = u := by
    funext i; simp [Pi.single_apply]
  rw [hv] at h; simpa only [mul_comm] using h

theorem packed_zero (b : ℤ) (hb : 0 < b) {k : ℕ} (u : Fin k → ℤ)
    (hc : ∀ i, |u i| < b) (h : ∑ j, u j * b^j.val = 0) : ∀ i, u i = 0 := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    let t := ∑ j : Fin k, u j.succ * b^j.val
    have ht : u 0 + t*b = 0 := by
      simpa [t,Fin.sum_univ_succ,pow_succ,mul_assoc,Finset.sum_mul] using h
    have hd : b ∣ u 0 := ⟨-t, by linarith⟩
    have hh : u 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      have hcast : ((u 0).natAbs : ℤ) < (b.natAbs:ℤ) := by simpa [Int.natCast_natAbs,abs_of_pos hb] using hc 0
      exact_mod_cast hcast
    have htz : t = 0 := by rw [hh,zero_add] at ht;exact (mul_eq_zero.mp ht).resolve_right (ne_of_gt hb)
    intro i
    refine Fin.cases hh (fun j => ?_) i
    exact ih (fun l => u l.succ) (fun l => hc l.succ) htz j

/-- Uniform absolute value and directional derivative bounds for integer circuits,
including the cancellations in the original histories. -/
def major (X W : ℕ) : Term n → ℕ × ℕ
 | .lit a => (a.natAbs,0) | .x => (X,0) | .param _ => (0,W)
 | .add a b => let A:=major X W a;let B:=major X W b; (A.1+B.1,A.2+B.2)
 | .mul a b => let A:=major X W a;let B:=major X W b; (A.1*B.1,A.2*B.1+A.1*B.2)
 | .pow a k => let A:=major X W a; (A.1^k,k*A.1^(k-1)*A.2)
theorem major_correct (e : Term n) (X W : ℕ) (x : ℤ) (w : Fin n → ℤ)
    (hx : |x| ≤ (X:ℤ)) (hw : ∀ i, |w i| ≤ (W:ℤ)) :
    |e.ev x 0| ≤ ((major X W e).1:ℤ) ∧ |e.du x w| ≤ ((major X W e).2:ℤ) := by
  induction e with
  | lit => simp [Term.ev,Term.du,major]
  | x => simpa [Term.ev,Term.du,major] using hx
  | param i => simpa [Term.ev,Term.du,major] using hw i
  | add a b ha hb =>
    simp only [Term.ev,Term.du,major,Nat.cast_add]
    exact ⟨(abs_add_le ..).trans (add_le_add ha.1 hb.1),(abs_add_le ..).trans (add_le_add ha.2 hb.2)⟩
  | mul a b ha hb =>
    simp only [Term.ev,Term.du,major,Nat.cast_add,Nat.cast_mul,abs_mul]
    constructor
    · gcongr <;> first | exact ha.1 | exact hb.1
    · apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      gcongr <;> first | exact ha.1 | exact hb.1 | exact ha.2 | exact hb.2
  | pow a k ha =>
    simp only [Term.ev,Term.du,major,Nat.cast_pow,Nat.cast_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg k : (0:ℤ) ≤ k)]
    constructor <;> gcongr <;> first | exact ha.1 | exact ha.2

#print axioms packed_zero
#print axioms major_correct
end MF25.ChapterSix.OpenRanks
