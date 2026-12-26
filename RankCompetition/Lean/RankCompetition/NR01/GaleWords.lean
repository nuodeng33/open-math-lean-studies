module

public import Mathlib.Tactic

/-!
Arithmetic for a finite list stored as consecutive binary fields.
All checks below are ordinary propositions on natural numbers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

namespace Bits
variable {w t n k j i x y : ℕ} {f : ℕ → ℕ}

def vec (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | t+1, a => a 0 + (vec w t (fun j => a (j+1)) <<< w)

def get (w x j : ℕ) := (x >>> (w*j)) % 2^w

def rep (w t : ℕ) :=
  if w = 0 then t else ((1 <<< (w*t))-1) / ((1 <<< w)-1)

theorem step (w t : ℕ) (f : ℕ → ℕ) :
    vec w (t+1) f = f 0 + 2^w * vec w t (fun j => f (j+1)) := by
  rw [vec, Nat.shiftLeft_eq, mul_comm (vec ..)]

theorem get_zero (w x : ℕ) : get w x 0 = x % 2^w := by simp [get]

theorem get_succ (w x j : ℕ) : get w x (j+1) = get w (x/2^w) j := by
  simp only [get,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add]
  rw [Nat.mul_succ,add_comm (w*j)]

theorem get_lt (w x j : ℕ) : get w x j < 2^w := Nat.mod_lt _ (by positivity)

theorem get_vec (hf : ∀ i < t, f i < 2^w) (hj : j < t) :
    get w (vec w t f) j = f j := by
  induction t generalizing j f with
  | zero => omega
  | succ t ih =>
    rw [step]
    cases j with
    | zero => rw [get_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ _))]
    | succ j =>
      rw [get_succ,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih (f:=fun i => f (i+1)) (fun i h => hf _ (by omega)) (by omega)

theorem vec_lt (hf : ∀ i < t, f i < 2^w) : vec w t f < 2^(w*t) := by
  induction t generalizing f with
  | zero => simp [vec]
  | succ t ih =>
    rw [step,Nat.mul_succ,pow_add]
    have hh := ih (f:=fun i => f (i+1)) (fun i h => hf _ (by omega))
    have h₁ := Nat.mul_le_mul_left (2^w) hh
    rw [Nat.mul_succ,mul_comm _ (2^(w*t))] at h₁
    exact lt_of_lt_of_le (Nat.add_lt_add_right (hf 0 (by omega)) _) (by
      rw [add_comm]
      exact h₁)

theorem vec_mul (w t c : ℕ) (f : ℕ → ℕ) :
    vec w t f * c = vec w t (fun i => f i * c) := by
  induction t generalizing f with
  | zero => simp [vec]
  | succ t ih =>
    rw [step,step,add_mul,mul_assoc,ih]

theorem rep_eq (w t : ℕ) : rep w t = vec w t (fun _ => 1) := by
  by_cases h : w = 0
  · subst w
    induction t with
    | zero => simp [rep,vec]
    | succ t ih => rw [step,← ih];simp [rep,add_comm]
  have hp : 1 < 2^w := one_lt_pow₀ (by decide) h
  have he : vec w t (fun _ => 1) * (2^w-1) + 1 = 2^(w*t) := by
    induction t with
    | zero => simp [vec]
    | succ t ih =>
      rw [step,Nat.mul_succ,pow_add,← ih]
      have := Nat.sub_add_cancel (show 1 ≤ 2^w by omega)
      rw [add_mul,one_mul,add_right_comm, this]
      ring
  rw [rep,ite_eq_right h,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,← he,
    Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

theorem rep_mul (w t c : ℕ) :
    rep w t * c = vec w t (fun _ => c) := by simp [rep_eq,vec_mul]

theorem get_rep_mul (hx : x < 2^w) (hj : j < t) :
    get w (rep w t * x) j = x := by
  rw [rep_mul]
  exact get_vec (f:=fun _ => x) (fun _ _ => hx) hj

theorem get_pack {a b : ℕ} {u : ℕ → ℕ → ℕ} (hu : ∀ i < a, ∀ j < b, u i j < 2^w)
    (hi : i < a) (hj : j < b) :
    get w (vec (w*b) a (fun l => vec w b (u l))) (b*i+j) = u i j := by
  let z := vec (w*b) a (fun l => vec w b (u l))
  have hz : get (w*b) z i = vec w b (u i) :=
    get_vec (f:=fun l => vec w b (u l)) (fun l h => vec_lt (hu l h)) hi
  have hg : get w (get (w*b) z i) j = get w z (b*i+j) := by
    have hl : j+1 ≤ b := hj
    have hm : 2^(w*j)*2^w ∣ 2^(w*b) := by
      rw [← pow_add,← Nat.mul_succ]
      exact pow_dvd_pow _ (Nat.mul_le_mul_left w hl)
    simp only [get,Nat.shiftRight_eq_div_pow,Nat.left_distrib w (b*i) j,← Nat.mul_assoc,
      pow_add,← Nat.div_div_eq_div_mul]
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hm, Nat.mod_mul_right_div_self]
  rw [← hg,hz]
  exact get_vec (hu _ hi) hj

end Bits

end RankCompetition.NR01.Gale
