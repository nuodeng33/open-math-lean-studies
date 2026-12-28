module

public import KhanSieve.Closing

/-! All terminal choices at every degree above the threshold must pass a finite test. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

def fourAll (q : Four) (f : ℕ → Bool) := f q.x && f q.y && f q.u && f q.v

def testAt (n e t : ℕ) (q : Four) (p : Move) : Bool :=
  fourAll q fun a => fourAll q fun b => !decide (possible q p n e t a b)

def finalTest (n e : ℕ) (q : Four) (p : Move) :=
  testAt n e 0 q p && testAt n e 1 q p && testAt n e 2 q p

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

variable {p : Move}

lemma four_true {f : ℕ → Bool} (ha : has q a) (h : fourAll q f = true) : f a = true := by
  simp only [fourAll,Bool.and_eq_true] at h
  rcases ha with rfl|rfl|rfl|rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  exact h.2

lemma closing_possible (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 9 ≤ n) (hm : n ≤ 12) (hr : r = n^2+n+t)
    (h : Shape D q) (he : Closing D n e r p a b) (hk : k ≤ e) :
    possible q p n k t a b := by
  have ha := last.operand
  have hb := last.ok.ord
  have ht := pay_extra last he h
  have hi := low_ranks tr last hn hm hr
  have hu := rank_le (D := D) hb
  have hv := rank_le (D := D) ha
  unfold possible
  dsimp only
  rw [← hr]
  refine ⟨hb,ha,by omega,?_,?_,?_,?_,?_⟩
  · rcases le_or_gt (a+b) r with h₁|h₁
    · exact Or.inl h₁
    have hh := last.low
    have := rank_le (D := D) h₁.le
    exact Or.inr (h.find (last.ok.matchTop.resolve_left (by omega)) (by omega))
  · rcases le_or_gt r (a+b) with h₁|h₁
    · exact Or.inl h₁
    have := last.ok.le
    exact Or.inr (h.find ((Finset.mem_insert.mp last.read).resolve_left (by omega)) (by omega))
  · by_cases hz : p.z = q.x
    · by_cases hl : q.x ≤ r
      · exact Or.inr (Or.inl hl)
      exact Or.inr (Or.inr ((he.drop (hz.symm ▸ h.rx) (by omega)).trans hz))
    exact Or.inl hz
  · have := last.major
    have := h.above a
    have := h.above (r-a)
    omega
  have := last.minor
  have := h.above b
  have := h.above (r-b)
  omega

theorem final_impossible (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 9 ≤ n) (hm : n ≤ 12) (hr : n^2+n ≤ r)
    (h : Shape D q) (he : Closing D n e r p a b) (hk : k ≤ e)
    (hc : finalTest n k q p = true) : False := by
  obtain ⟨t,hr⟩ := Nat.exists_eq_add_of_le hr
  have hi := low_ranks tr last hn hm hr
  have ht := final_excess tr last hn hm hr
  have hu := rank_le (D := D) last.ok.ord
  simp only [finalTest,Bool.and_eq_true] at hc
  have hg : testAt n k t q p = true := by
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
    · exact hc.1.1
    · exact hc.1.2
    exact hc.2
  have hx := four_true (h.find last.ok.right hi)
    (four_true (h.find last.ok.left (by omega)) hg)
  have hp := closing_possible tr last hn hm hr h he hk
  simp only [hp,decide_true,Bool.not_true,Bool.false_eq_true] at hx

end
end MultiplicationBudget.KhanSieve
