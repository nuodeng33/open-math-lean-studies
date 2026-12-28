module

public import TaperedConstruction.Layer

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

/-- Active chains at level s are exactly those indexed by i < w s. -/
structure Widths where
  w : ℕ → ℕ
  taper : Antitone w
  positive : 0 < w 0

structure Bundle where
  V : Space ℝ
  Y : ℕ → ℝ[X]
  Z : ℕ → Space ℝ

def initialSpace (a : ℕ) : Space ℝ :=
  Submodule.span ℝ (Set.range fun i : Fin a => (X:ℝ[X])^i.val)

open Classical in
def rate (V : Space ℝ) (n b : ℕ) : ℝ :=
  if h : Prefix V n then (h.upper_all b).choose else 1

theorem rate_spec {V : Space ℝ} {n : ℕ} (h : Prefix V n) (b : ℕ) :
    0 < rate V n b ∧ ∀ i < b, Upper V n b (mark (rate V n b) i) := by
  rw [rate,dite_eq_left h]
  exact (h.upper_all b).choose_spec

namespace Widths

def N (p : Widths) : ℕ → ℕ
  | 0 => p.w 0
  | s+1 => p.N s + p.w (s+1)

def step (p : Widths) (s : ℕ) := e (p.N s) (p.w (s+1))

def L (p : Widths) : ℕ → ℕ
  | 0 => p.w 0
  | s+1 => p.L s + p.step s

def cap (p : Widths) (s : ℕ) := 4*p.w 0*2^s

variable (p : Widths)

def dataAt : ℕ → Bundle
  | 0 => ⟨initialSpace (p.w 0),fun _ => 0,fun _ => initialSpace (p.w 0)⟩
  | s+1 =>
    let d := dataAt s
    let n := p.N s
    let b := p.w (s+1)
    let τ := rate d.V n b
    ⟨source d.V n b τ d.Y, sourceValue n b τ d.Y,
      fun i => side d.V (d.Z i) n b τ d.Y i⟩

def τ (s : ℕ) := rate (p.dataAt s).V (p.N s) (p.w (s+1))

theorem initial_powers (s i : ℕ) (hi : i < p.w 0) :
    X^i ∈ (p.dataAt s).V := by
  induction s with
  | zero =>
    change X^i ∈ initialSpace (p.w 0)
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  | succ s ih =>
    rw [dataAt]
    exact Submodule.mem_sup_left ih

theorem source_rich (s : ℕ) : Prefix (p.dataAt s).V (p.N s) := by
  induction s with
  | zero =>
    rw [N]
    exact Prefix.of_monomials (p.initial_powers 0)
  | succ s ih =>
    rw [N,dataAt]
    exact source_prefix ih (rate_spec ih _).1

theorem rate_pos (s : ℕ) : 0 < p.τ s := (rate_spec (p.source_rich s) _).1

theorem side_rich (s : ℕ) {i : ℕ} (hi : i < p.w s) : Prefix ((p.dataAt s).Z i) (p.L s) := by
  induction s with
  | zero => exact p.source_rich 0
  | succ s ih =>
    have hh := p.source_rich s
    rw [L,dataAt]
    exact side_prefix hh (ih (hi.trans_le (p.taper (Nat.le_succ _))))
      (fun j hj => p.initial_powers s j (hj.trans_le (p.taper (Nat.zero_le _))))
      (p.rate_pos s) ((rate_spec hh _).2 _ hi)

theorem w_le (s : ℕ) : p.w s ≤ p.w 0 := p.taper (Nat.zero_le _)

theorem N_mono : Monotone p.N :=
  monotone_nat_of_le_succ (fun s => by rw [N]; omega)

theorem step_lower (s : ℕ) : p.N (s+1) ≤ p.step s := by
  rw [N,step,e]
  omega

theorem first_le (s : ℕ) : p.w 0 ≤ p.N s := by
  simpa only [N] using p.N_mono (Nat.zero_le s)

theorem cap_double (s : ℕ) : p.cap (s+1) = p.cap s + p.cap s := by
  rw [cap,cap,pow_succ]
  ring

theorem step_cap (s : ℕ) : p.step s ≤ p.cap s := by
  induction s with
  | zero => rw [step,e,N,cap,pow_zero]; have := p.w_le (0+1); omega
  | succ s ih =>
    rw [cap_double]
    have h₁ := p.first_le s
    have h₂ := p.w_le (s+1)
    have h₃ := p.w_le (s+1+1)
    rw [step,e] at ih ⊢
    rw [N]
    omega

theorem cap_mono : Monotone p.cap :=
  monotone_nat_of_le_succ (fun s => by rw [cap_double]; omega)

end Widths

end
end MultiplicationBudget.TaperedConstruction
