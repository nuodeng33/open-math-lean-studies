module

public import TaperedConstruction.Rank

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

/-- A partial computation, with at most n ordinary products of degrees ≤ r.
Its output is a space of available registers for the next computation. -/
inductive Build {ι : Type*} (r : ℕ) : Bank ι → ℕ → Bank ι → Prop where
  | stay (V : Bank ι) : Build r V 0 V
  | gate {V : Bank ι} {P Q : Formal ι} (hp : P ∈ V) (hq : Q ∈ V)
      (hc : (P*Q).natDegree ≤ r) : Build r V 1 (adjoin V (P*Q))
  | step {V : Bank ι} {A D P Q : Formal ι} (ha : A ∈ V) (hd : D ∈ V)
      (had : A*D ∈ V) (hp : P ∈ V) (hq : Q ∈ V)
      (hc : ((A + (ε : Weights ι) • Q)*(D + (ε : Weights ι) • P)).natDegree ≤ r) :
      Build r V 1 (adjoin V (corrected ε A D P Q))
  | merge {U V W : Bank ι} {a b n : ℕ} (left : Build r U a V)
      (right : Build r V b W) (h : a+b ≤ n) : Build r U n W

variable {ι : Type*} {U V W : Bank ι} {a b n r : ℕ}

theorem Build.include (h : Build r U n V) : U ≤ V := by
  induction h with
  | stay => exact le_rfl
  | gate | step => exact le_sup_left
  | merge _ _ _ l r => exact l.trans r

theorem Build.weaken (h : Build r U a V) (ha : a ≤ n) : Build r U n V :=
  .merge h (.stay _) ha

theorem Build.then_do (h : Build r U a V) (g : Build r V b W) : Build r U (a+b) W :=
  .merge h g le_rfl

theorem Build.capped (h : Build r U n V) (hr : r ≤ b) : Build b U n V := by
  induction h with
  | stay => exact .stay _
  | gate hp hq hc => exact .gate hp hq (hc.trans hr)
  | step ha hd had hp hq hc => exact .step ha hd had hp hq (hc.trans hr)
  | merge _ _ hn l r => exact .merge l r hn

theorem Build.prepend (h : Build r U n V) {f : Formal ι}
    (rest : Schedule r ε V b f) : ∃ j ≤ b+n, Schedule r ε U j f := by
  induction h generalizing b with
  | stay => exact ⟨b,le_rfl,rest⟩
  | gate hp hq hc => exact ⟨b+1,le_rfl,.gate hp hq hc rest⟩
  | step ha hd had hp hq hc => exact ⟨b+1,le_rfl,.step ha hd had hp hq hc rest⟩
  | merge _ _ h l r =>
    obtain ⟨k,hk,run⟩ := r rest
    obtain ⟨j,hj,prog⟩ := l run
    exact ⟨j,by omega,prog⟩

theorem Build.output (h : Build r U n V) {f : Formal ι} (hf : f ∈ V) :
    ∃ j ≤ n, Schedule r ε U j f := by
  simpa only [Nat.zero_add] using h.prepend (Schedule.finish hf)

/-- Supply many registers. Each one can use the original shared space. -/
theorem assemble (f : ℕ → Formal ι)
    (make : ∀ j < n, ∀ W, U ≤ W → ∃ Z, Build r W a Z ∧ f j ∈ Z) :
    ∃ V, Build r U (n*a) V ∧ ∀ j < n, f j ∈ V := by
  induction n with
  | zero => exact ⟨U,by rw [Nat.zero_mul]; exact .stay _,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨V,hv,all⟩ := ih (fun j hj => make j (by omega))
    obtain ⟨Z,hz,mem⟩ := make n (by omega) _ hv.include
    refine ⟨Z,.merge hv hz (by rw [Nat.succ_mul]),fun j hj => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact hz.include (all j lt)
    · exact mem

theorem Build.true_output {V : Bank (Fin (r+1))} {p : Formal (Fin (r+1))}
    (h : Build r (start _) n V) (hp : p ∈ V) (hd : p.natDegree ≤ r)
    (hz : origin p = 0) (hr : ∀ i, Starts (variation i p) i.val) :
    Through n r := by
  obtain ⟨k,hk,run⟩ := h.output hp
  exact (regular_of_starts run hd hz hr).through hk

end
end MultiplicationBudget.TaperedConstruction
