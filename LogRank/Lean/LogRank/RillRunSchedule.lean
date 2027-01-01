module

public import LogRank.RillRunPlan

/-! Use n equal blocks and a final block at precision one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

inductive Rate (n : ℕ) : ℕ → ℕ → Prop where
  | tail : Rate n 1 4
  | rise {i : ℕ} (hi : i < n) : Rate n (n*(i+1)) (8*(n-1)*(i+1))

theorem Rate.bounds (hr : Rate n a b) (hn : 8 ≤ n) :
    1 ≤ a ∧ a ≤ n^2 ∧ b ≤ 8*a ∧ 4*b+1 ≤ (16*a-4)*4 ∧
    (4*b+2)*n ≤ (16*a-6)*(2*n-1) := by
  cases hr with
  | tail =>
    have : 1 ≤ n^2 := one_le_pow₀ (by omega)
    omega
  | @rise i hi =>
    have h : n*(i+1) ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left n hi
    have ha : 8 ≤ n*(i+1) := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨by omega,h,?_,?_,?_⟩
    · rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    · have hx := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (i+1) (Nat.sub_le n 1))
      rw [Nat.mul_assoc]
      omega
    · have h1 : 2*n-1+1 = 2*n := by omega
      have h2 : 16*(n*(i+1))-6+6 = 16*(n*(i+1)) := by omega
      have h3 : n-1+1 = n := by omega
      nlinarith only [congrArg (fun z => z*(2*n-1)) h2,congrArg (fun z => 32*z*(i+1)*n) h3,
        congrArg (fun z => 16*n*(i+1)*z) h1,h1,hn,Nat.zero_le (n*i)]

def Allowed (n p a t : ℕ) : Prop :=
  (64*n+30)*a*p ≤ (64*n+30)*n*p+(2*n+9)*t

inductive Run (n p : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (t m : ℕ) : Run n p t 0 m m
  | step {a b t j m l : ℕ} (hr : Rate n a b) (ha : Allowed n p a t)
      (hm : 10 ≤ m) (hf : 16*a ≤ m+b+3)
      (rest : Run n p (t+1) j m l) : Run n p t (j+1) (m+b) l

def duration (n p : ℕ) := 32*n*p*n + 4*n^2

def first (n p : ℕ) := 10+16*n^2+4*(n-1)*n*(n+1)*(32*n*p)

namespace Run
variable {i h : ℕ}

theorem block (hr : Rate n a b) (ha : Allowed n p a t) (hm : 10 ≤ m)
    (hf : 16*a ≤ m+b+3) (rest : Run n p (t+h) j m l) :
    Run n p t (h+j) (m+h*b) l := by
  induction h generalizing t with
  | zero => simpa using rest
  | succ h ih =>
    rw [Nat.succ_add,Nat.succ_mul,← Nat.add_assoc]
    rw [show t+(h+1) = t+1+h by omega] at rest
    apply step hr ha (by omega) (by omega)
    exact ih (ha.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ _)))) rest

theorem ramp (hi : i ≤ n) (hm : 16*n^2+10 ≤ m)
    (rest : Run n p (32*n*p*i) j m l) :
    Run n p 0 (32*n*p*i+j) (m+4*(n-1)*i*(i+1)*(32*n*p)) l := by
  induction i generalizing j m with
  | zero => simpa using rest
  | succ i ih =>
    have ha : Allowed n p (n*(i+1)) (32*n*p*i) := by
      unfold Allowed
      ring_nf
      omega
    rw [Nat.mul_succ] at rest
    have hu : n*(i+1) ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left n hi
    have hh := block (Rate.rise hi) ha (by omega) (by omega) rest
    have hv := ih (by omega) (by omega) hh
    rw [Nat.mul_succ (32*n*p),Nat.add_assoc (32*n*p*i)]
    convert hv using 1
    ring

theorem schedule (hn : 8 ≤ n) (p : ℕ) : Run n p 0 (duration n p) (first n p) 10 := by
  have ht : Allowed n p 1 (32*n*p*n) := by
    unfold Allowed
    rw [mul_one]
    exact (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right _ (by omega : 0 < n))).trans
      (Nat.le_add_right _ _)
  have h₀ := block (h := 4*n^2) Rate.tail ht le_rfl (by decide) (stop _ 10)
  rw [Nat.add_zero,show 10+4*n^2*4 = 10+16*n^2 by ring] at h₀
  exact ramp le_rfl (by omega) h₀

end Run

end LogRank.RillRun
