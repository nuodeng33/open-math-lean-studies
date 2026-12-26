module

public import TaperedConstruction.Widths
public import TaperedConstruction.Available

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

namespace Widths
variable (p : Widths)

/-- Last layer reached by chain i after processing stages up to s. -/
def stop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s+1, i => if i < p.w (s+1) then s+1 else stop s i

theorem stop_active {s i : ℕ} (h : i < p.w s) : p.stop s i = s := by
  cases s with
  | zero => rfl
  | succ t => rw [stop,ite_eq_left h]

theorem stop_le (s i : ℕ) : p.stop s i ≤ s := by
  induction s <;> simp only [stop]
  · exact le_rfl
  · split <;> omega

theorem at_stop {i : ℕ} (h : i < p.w 0) (s : ℕ) : i < p.w (p.stop s i) := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [stop]
    split
    · assumption
    · exact ih

theorem stop_last {s i k : ℕ} (h : i < p.w k) (hk : k ≤ s)
    (hl : s = k ∨ p.w (k+1) ≤ i) : p.stop s i = k := by
  induction s, hk using Nat.le_induction with
  | base => exact p.stop_active h
  | succ s hs ih =>
    have hb : p.w (k+1) ≤ i := by omega
    have hc := p.taper (Nat.succ_le_succ hs)
    rw [stop,ite_eq_right (not_lt.mpr (hc.trans hb))]
    exact ih (.inr hb)

variable {ι : Type*}

/-- Required fixed powers, with separate provision for the subtracted
product of the two multipliers. -/
structure Ready (s : ℕ) (V : Bank ι) : Prop where
  initial : ∀ i < p.w 0, fixed (X^i) ∈ V
  first : ∀ k < s, fixed (X^(p.step k)) ∈ V
  second : ∀ k < s, ∀ c, fixed (D (p.N k) (p.w (k+1)) c) ∈ V
  both : ∀ k < s, ∀ c, fixed ((X^(p.step k)) * D (p.N k) (p.w (k+1)) c) ∈ V
  diag : ∀ k < s, fixed (diagonal (p.N k) (p.w (k+1))) ∈ V

variable {p} {s : ℕ} {V W : Bank ι}

theorem Ready.prev (h : p.Ready (s+1) V) : p.Ready s V :=
  ⟨h.initial,fun k hk => h.first k (by omega),fun k hk => h.second k (by omega),
   fun k hk => h.both k (by omega),fun k hk => h.diag k (by omega)⟩

theorem Ready.transport (h : p.Ready s V) (le : V ≤ W) : p.Ready s W :=
  ⟨fun i hi => le (h.initial i hi),fun k hk => le (h.first k hk),
    fun k hk c => le (h.second k hk c),fun k hk c => le (h.both k hk c),
    fun k hk => le (h.diag k hk)⟩

theorem Ready.initial_bound (h : p.Ready s V) {i k : ℕ} (hi : i < p.w 0) :
    Usable V (p.cap k) (fixed (X^i)) := by
  refine ⟨h.initial i hi,natDegree_map_le.trans ?_⟩
  rw [natDegree_X_pow]
  exact (show i ≤ p.cap 0 by rw [cap,pow_zero]; omega).trans (p.cap_mono (Nat.zero_le k))

theorem Ready.initial_available (h : p.Ready s V) :
    (p.dataAt 0).V ≤ available V (p.cap 0) := by
  rw [dataAt]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (h.initial_bound (k := 0) i.isLt).available_fixed

end Widths
end
end MultiplicationBudget.TaperedConstruction
