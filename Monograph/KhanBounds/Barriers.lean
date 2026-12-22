module

public import KhanBounds.Seeds

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y n e r c : ℕ}

lemma at_level (hn : 13 ≤ n) : n^2+n < threshold n ∧
    4*(n^2+n+1) < 3*threshold (n+1) ∧ 2*(n^2+n+2) < threshold (n+2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h₁ := (next_threshold n).1
    have h₂ := (next_threshold (n+1)).1
    have h₃ := (next_threshold (n+2)).1
    have big : 6*n+6 ≤ n^2+n := by nlinarith
    rw [show n+1+1=n+2 by omega,show n+1+2=n+2+1 by omega]
    change 4 * threshold (n+1) ≤ 3 * threshold (n+2) at h₂
    constructor
    · nlinarith only [big,ih.1,h₁]
    constructor
    · nlinarith only [big,ih.2.1,h₂]
    nlinarith only [big,ih.2.2,h₃]

lemma beyond (hn : 13 ≤ n) (hc : n+2 ≤ c) : 2*(n^2+c) < threshold c := by
  induction c, hc using Nat.le_induction with
  | base => simpa only [←Nat.add_assoc] using (at_level hn).2.2
  | succ c hc ih =>
    have := (next_threshold c).1
    omega

lemma Crown.extras (h : Crown D r x y) (ha : a ≤ r) :
    2*rank D r ≤ rank D a + rank D (r-a) ∧
    (r < 2*x → 2*rank D r + 1 ≤ rank D a + rank D (r-a)) ∧
    (r < x+y → 2*rank D r + 2 ≤ rank D a + rank D (r-a)) := by
  have p : rank D r ≤ rank D a := rank_le ha
  have q : rank D r ≤ rank D (r-a) := rank_le (Nat.sub_le ..)
  have le : rank D r ≤ rank D x := rank_le h.small
  have lt := rank_lt h.strict h.top
  have weak (u : ℕ) (hu : u < x) : rank D r < rank D u :=
    le.trans_lt (rank_lt hu h.top)
  have strong (u : ℕ) (hu : u < y) : rank D r + 2 ≤ rank D u := by
    have := rank_lt hu h.next
    omega
  refine ⟨by omega,fun hi => ?_,fun hi => ?_⟩
  · rcases lt_or_ge a x with h|h
    · have := weak a h
      omega
    have := weak (r-a) (by omega)
    omega
  rcases lt_or_ge a y with h|h
  · have := strong a h
    omega
  rcases lt_or_ge (r-a) y with h|h
  · have := strong (r-a) h
    omega
  have := weak a (by omega)
  have := weak (r-a) (by omega)
  omega

theorem Last.contradiction (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 13 ≤ n) (hr : n^2+n ≤ r) : False := by
  obtain ⟨x,y,hx,hp⟩ := tr.good (by omega) (by omega : 8 ≤ r)
  obtain ⟨e₀,e₁,e₂⟩ := hx.extras last.operand
  have bound := last.major
  have low := hx.small
  have twice := hx.twice
  have ht := at_level hn
  let c := 2*n+2-(e+2*rank D r)
  have cdef : c + e + 2*rank D r = 2*n+2 := by unfold c;omega
  have clog := hp c cdef.le
  rcases lt_or_ge c (n+2) with early|late
  · rcases lt_or_ge c (n+1) with first|second
    · have h₁ := hp n (by omega)
      have := e₁ (by omega)
      omega
    have h₂ := hp (n+1) (by omega)
    have := e₂ (by omega)
    omega
  have := beyond hn late
  omega

end
end MultiplicationBudget.KhanBounds
