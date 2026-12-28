module

public import TaperedConstruction.Tools

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

namespace Widths

variable {ι : Type*} {r s k : ℕ} {p : Widths}

def startCost (p : Widths) (s k : ℕ) := p.w 0 + s*(15*k+1)

theorem setup (p : Widths) (hr : r ≤ 2^k) (hc : p.cap s ≤ r) :
    ∃ W : Bank ι, Build r (start _) (p.startCost s k) W ∧
      (∀ i ≤ p.w 0, X^i ∈ W) ∧ p.Ready s W := by
  induction s with
  | zero =>
    have hn : p.w 0 ≤ r := by rw [cap,pow_zero] at hc; omega
    obtain ⟨W,hw,hp⟩ := Base.initial (ι := ι) Base.start hn
    rw [startCost,Nat.zero_mul,Nat.add_zero]
    exact ⟨W,hw,hp,fun i hi => by rw [fixed_power]; exact hp i hi.le,
      fun _ hl => by omega,fun _ hl => by omega,fun _ hl => by omega,fun _ hl => by omega⟩
  | succ s ih =>
    obtain ⟨U,hu,hp,ready⟩ := ih ((p.cap_mono (Nat.le_succ s)).trans hc)
    have he : e (p.N s) (p.w (s+1)) + e (p.N s) (p.w (s+1)) ≤ r := by
      rw [cap_double] at hc
      exact (Nat.add_le_add (p.step_cap _) (p.step_cap _)).trans hc
    obtain ⟨W,hw,tools⟩ := (Base.transport Base.start hu.include).tools hr he
      (fun j hj => hp j (hj.le.trans (p.w_le _)))
    have hold := ready.transport hw.include
    refine ⟨W,.merge hu hw ?_,fun i hi => hw.include (hp i hi),hold.initial,
      fun j hj => ?_,fun j hj => ?_,fun j hj => ?_,fun j hj => ?_⟩
    · rw [startCost,startCost,Nat.succ_mul s,Nat.add_assoc]
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact hold.first _ lt
      · exact tools.first
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact hold.second _ lt
      · exact tools.second
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact hold.both _ lt
      · exact tools.both
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact hold.diag _ lt
      · exact tools.diag

/-- All stages and all fixed data needed for the paired outputs. -/
theorem produce [Fintype ι] (hr : r ≤ 2^k) (hc : p.cap s ≤ r)
    {d g : Request ι} (hd : p.Allowed s d) (hg : p.freeAllowed s g) :
    ∃ W, Build r (start _) (p.N s + s*(15*k+1)) W ∧
      (∀ i ≤ p.w 0, X^i ∈ W) ∧ p.Ready s W ∧
      ∃ F G, p.Carries s W F d ∧ p.freeCarries s W G g := by
  obtain ⟨V,hv,hp,ready⟩ := p.setup (ι := ι) hr hc
  obtain ⟨W,hw,rest⟩ := ready.pairs hc hd hg
  refine ⟨W,.merge hv hw ?_,fun i hi => hw.include (hp i hi),ready.transport hw.include,rest⟩
  rw [startCost]
  have hh := p.first_le s
  omega

end Widths
end
end MultiplicationBudget.TaperedConstruction
