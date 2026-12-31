import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace PFCap
theorem step {q k L : ℕ} (hk : k+1 ≤ q)
    (left : (k+1) * q.choose (k+1) ∣ L)
    (right : (k+2) * (q+1).choose (k+2) ∣ L) :
    (k+1) * (q+1).choose (k+1) ∣ L := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  have k1 : (k+1) * a = (q+1) * b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hk)
    calc
      _ = L := by rw [ha]; ring
      _ = (q+1).choose (k+2)*(k+2)*b := by rw [hb]; ring
      _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring
  have eq : (k+1)*(q+1).choose (k+1)*a =
      (k+1)*(q+1).choose (k+1)*b+L := by
    calc
      _ = q.choose k * ((k+1)*a) + (k+1)*q.choose (k+1)*a := by
        rw [Nat.choose_succ_succ]; ring
      _ = q.choose k * ((q+1)*b) + L := by rw [k1,ha]
      _ = (q+1)*q.choose k*b+L := by ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring
  refine ⟨a-b,?_⟩
  rw [Nat.mul_sub,eq,Nat.add_sub_cancel_left]

theorem denominator {q k L : ℕ} (hk : 1 ≤ k) (hq : k ≤ q)
    (h : ∀ j, k ≤ j → j ≤ q → j ∣ L) : k*q.choose k ∣ L := by
  have aux (w q k : ℕ) (hw : q=k+w) (hk : 1 ≤ k)
      (h : ∀ j, k ≤ j → j ≤ q → j ∣ L) : k*q.choose k ∣ L := by
    induction w generalizing q k with
    | zero =>
      rw [Nat.add_zero] at hw
      subst q
      simpa using h k (le_refl k) (le_refl k)
    | succ w ih =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
      apply step (by omega)
      · exact ih r (l+1) (by omega) (by omega) (fun j a b => h j a (by omega))
      · exact ih (r+1) (l+2) (by omega) (by omega) (fun j a b => h j (by omega) b)
  exact aux (q-k) q k (by omega) hk h

def endpoint (d L q : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ q → d^(j-1)*j*(j-1) ∣ L

def interior (d L q : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ q → ∀ k, 1 ≤ k → k < j → d^k * (k*j.choose k) ∣ L

theorem exactDenominators {d L q : ℕ} (hd : 0 < d) :
    endpoint d L q ↔ interior d L q := by
  constructor
  · intro E j _ hj k k1 kj
    have dk : d^k ∣ L := (dvd_mul_right _ (k*(k+1))).trans (by
      have h := E (k+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h
      convert h using 1
      ring)
    obtain ⟨a,rfl⟩ := dk
    apply Nat.mul_dvd_mul_left
    apply denominator k1 (by omega)
    intro i lo hi
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hd)
    by_cases ix : i=k
    · subst i
      have e := E (k+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at e
      have s : d^k*(k+1)*k = d^k*k*(k+1) := by ring
      rw [s] at e
      exact (dvd_mul_right _ _).trans e
    · have e := E i (by omega) (by omega)
      exact (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow d (by omega)) i).trans
        ((dvd_mul_right _ _).trans e)
  · intro P j lo hi
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have e := P (t+1) lo hi t (by omega) (by omega)
    change d^t*(t+1)*t ∣ L
    rw [Nat.choose_succ_self_right] at e
    convert e using 1
    ring


def exponent (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => (exponent d (n+1)).lcm (d^(n+1)*(n+2)*(n+1))

theorem exponent_dvd (d q L : ℕ) :
    exponent d q ∣ L ↔ endpoint d L q := by
  induction q with
  | zero =>
    constructor
    · intro _ j lo hi
      omega
    · intro _
      exact one_dvd _
  | succ q ih =>
    cases q with
    | zero =>
      constructor
      · intro _ j lo hi
        omega
      · intro _
        exact one_dvd _
    | succ q =>
      rw [exponent]
      constructor
      · intro h j lo hi
        have hl := (Nat.dvd_lcm_left _ _).trans h
        have hr := (Nat.dvd_lcm_right _ _).trans h
        by_cases a : j ≤ q+1
        · exact ih.mp hl j lo a
        · have : j=q+2 := by omega
          rw [this]
          exact hr
      · intro h
        refine Nat.lcm_dvd (ih.mpr ?_) ?_
        · intro j lo hi
          exact h j lo (by omega)
        · exact h (q+2) (by omega) (by omega)

theorem all_denominators (d q L : ℕ) (hd : 0 < d) :
    exponent d q ∣ L ↔ interior d L q :=
  (exponent_dvd d q L).trans (exactDenominators hd)

theorem degree_two : exponent 1 21 = 232792560 := by decide +kernel
theorem two_part : 16 ∣ exponent 1 21 ∧ ¬32 ∣ exponent 1 21 := by
  rw [degree_two]
  decide +kernel
theorem degree_four : 2^22 ∣ exponent 2 21 ∧ ¬2^23 ∣ exponent 2 21 := by
  decide +kernel

end PFCap
