module

public import KhanSieve.TwoClean

/-! Remove normalization and ordering restrictions, then exhaust all four remaining budgets. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

omit [CharZero K] in
lemma ordered_clean (unit : (1:K[X]) ∈ V) (hf : f ∈ V) (hg : g ∈ V) (out : f*g ∉ V) :
    ∃ u v : K[X], Clean V u ∧ Clean V v ∧ v.natDegree ≤ u.natDegree ∧
      u*v ∉ V ∧ adjoin V (f*g) = adjoin V (u*v) := by
  obtain ⟨u,v,hu,hv,_,_,fresh,id⟩ := normalize_pair unit hf hg out
  rcases le_total v.natDegree u.natDegree with le|le
  · exact ⟨u,v,hu,hv,le,fresh,id⟩
  rw [mul_comm u v] at id fresh
  exact ⟨v,u,hv,hu,le,fresh,id⟩

theorem two_products (hist : History b k V) (hf : f ∈ V) (hg : g ∈ V) (old : f*g ∉ V)
    (hF : F ∈ adjoin V (f*g)) (hG : G ∈ adjoin V (f*g)) (fresh : F*G ∉ adjoin V (f*g))
    (hit : p ∈ adjoin (adjoin V (f*g)) (F*G)) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (hn : 9 ≤ k+1) (hm : k+1 ≤ 12) (big : (k+1)^2+(k+1) ≤ r) : False := by
  obtain ⟨u,v,hu,hv,le,hout,id⟩ := ordered_clean (unit_mem hist) hf hg old
  rw [id] at hF hG fresh hit
  obtain ⟨U,T,hU,hT,ord,hfresh,jd⟩ := ordered_clean (old_mem (unit_mem hist)) hF hG fresh
  rw [jd] at hit
  exact two_clean hist hu hv le hout hU hT ord hfresh hit hd hi hn hm big

theorem four_budgets (h : IndependentPoint b (k+1+1) r) (hn : 9 ≤ k+1) (hm : k+1 ≤ 12)
    (big : (k+1)^2+(k+1) ≤ r) : False := by
  obtain ⟨K,_,_,p,j,V,hj,hist,hit,hd,hi⟩ := h.history
  have eq : j = k+1+1 := by
    by_contra ne
    have := Nat.pow_le_pow_left (show j ≤ k+1 by omega) 2
    have := (history_budget hist).upper hit hi
    omega
  subst j
  cases hist with
  | @step _ _ F G prev hF hG _ fresh =>
    cases prev with
    | @step _ V f g old hf hg _ out =>
      exact two_products old hf hg out hF hG fresh hit hd hi hn hm big

end
end MultiplicationBudget.KhanSieve
