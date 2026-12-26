module

public import KhanSieve.Advance

/-! Every low-cost transition involves one of six ordered pairs. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

inductive Pairing (q : Four) : ℕ → ℕ → Prop where
  | xx : Pairing q q.x q.x
  | xy : Pairing q q.x q.y
  | xu : Pairing q q.x q.u
  | xv : Pairing q q.x q.v
  | yy : Pairing q q.y q.y
  | yu : Pairing q q.y q.u

lemma pair_cases (h : Shape D q) (ok : Choice D a b z) (hf : fee D k a b z ≤ 3) :
    Pairing q a b := by
  have hr := (fee_lower D k a b z).trans hf
  have ho := rank_le (D := D) ok.ord
  have he := h.find ok.right (by omega)
  rcases (show rank D a = 0 ∨ rank D a = 1 by omega) with h₀|h₁
  · have ha := eq_rank ok.left h.x (h₀.trans h.rx.symm)
    subst a
    rcases he with rfl|rfl|rfl|rfl
    · exact .xx
    · exact .xy
    · exact .xu
    exact .xv
  have ha := eq_rank ok.left h.y (h₁.trans h.ry.symm)
  have hb : b=q.y ∨ b=q.u := by
    rcases (show rank D b = 1 ∨ rank D b = 2 by omega) with h₂|h₂
    · exact Or.inl (eq_rank ok.right h.y (h₂.trans h.ry.symm))
    exact Or.inr (eq_rank ok.right h.u (h₂.trans h.ru.symm))
  subst a
  rcases hb with rfl|rfl
  · exact .yy
  exact .yu

lemma Shape.unique_high (h : Shape D q) {j : ℕ} (hj : j ∈ D) (hh : q.y < j) : j = q.x := by
  have := rank_lt hh hj
  have := h.ry
  exact eq_rank hj h.x (by have := h.rx;omega)

lemma Shape.high_unchanged (h : Shape D q) (ok : Choice D a b z)
    (hh : q.y < a+b) (ne : a+b ≠ q.x) : z = a+b :=
  ok.matchTop.resolve_right (fun ha => ne (h.unique_high ha hh))

lemma Shape.doubling (h : Shape D q) (tr : Track D k e) : q.x ≤ 2*q.y := by
  have hy : 1 ≤ q.y := by have := h.order;omega
  have hi := spread tr (r := q.y) hy (fun _ _ he => he) _ h.x
  rwa [h.ry,pow_one] at hi

lemma forced_higher (h : Shape D q) (hj : a ∈ D) (ha : 0 < a)
    (hb : a < b) (hu : q.y+a < q.x) (hz : z < q.y+a) :
    a ∈ forced D q.y b z := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj,ha,hb⟩,hz,
    fun he => hu.ne (h.unique_high he (by omega))⟩

end
end MultiplicationBudget.KhanSieve
