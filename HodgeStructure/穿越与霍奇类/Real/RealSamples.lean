import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
open Finset Polynomial
open scoped Classical
noncomputable section
namespace OrderWindow

/-- In increasing order the parities alternate. No spacing constraint is imposed. -/
def Alternates (T : Finset ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a < b → (∀ c ∈ T, a < c → c < b → False) → a%2 ≠ b%2

/-- No nonzero real polynomial on these degrees vanishes on all source values. -/
def Separates (S : Finset ℝ) (T : Finset ℕ) : Prop :=
  ∀ P : Polynomial ℝ, P.support ⊆ T → (∀ x ∈ S, P.eval x = 0) → P = 0

theorem count_positive (S : Finset ℝ) (P : Polynomial ℝ) (hp : P ≠ 0)
    (hpos : ∀ x ∈ S, 0 < x) (h : ∀ x ∈ S, P.eval x = 0) :
    S.card ≤ P.signVariations := by
  have sub : S ⊆ (P.roots.filter (0 < ·)).toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(mem_roots hp).mpr (h x hx), hpos x hx⟩)
  refine (card_le_card sub).trans (Multiset.toFinset_card_le _ |>.trans ?_)
  rw [← Multiset.countP_eq_card_filter]
  exact P.roots_countP_pos_le_signVariations

theorem count_signed (S : Finset ℝ) (P Q : Polynomial ℝ) (hp : P ≠ 0) (hq : Q ≠ 0)
    (h0 : (0 : ℝ) ∉ S) (h : ∀ x ∈ S, P.eval x = 0) (hf : ∀ x, Q.eval x = P.eval (-x)) :
    S.card ≤ P.signVariations + Q.signVariations := by
  rw [← card_filter_add_card_filter_not (s := S) (fun x => (0:ℝ) < x)]
  refine Nat.add_le_add (count_positive _ P hp (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx => h _ (mem_filter.mp hx).1)) ?_
  rw [← card_image_of_injective _ (neg_injective (G := ℝ))]
  apply count_positive _ Q hq
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) (fun h => h0 (h ▸ hy)))
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [hf,neg_neg,h y (mem_filter.mp hy).1]

theorem count_support (P : Polynomial ℝ) (hp : P ≠ 0) :
    P.signVariations < P.support.card := by
  generalize hv : P.support.card = v
  induction v using Nat.strong_induction_on generalizing P with
  | ind v ih =>
    have hv' : 0 < P.support.card := card_pos.mpr (support_nonempty.mpr hp)
    rw [signVariations_eq_eraseLead_add_ite hp]
    by_cases he : P.eraseLead = 0
    · have hs : SignType.sign P.leadingCoeff ≠ 0 := by simp [hp]
      simpa [he,hs,hv] using hv'
    have he' := ih P.eraseLead.support.card (by rw [card_support_eraseLead]; omega)
      P.eraseLead he rfl
    rw [card_support_eraseLead] at he'
    split <;> omega

theorem positive_separates (S : Finset ℝ) (T : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hcard : T.card ≤ S.card) : Separates S T := by
  intro P hs h
  by_contra hp
  exact (count_support P hp).not_ge
    ((card_le_card hs).trans (hcard.trans (count_positive S P hp hpos h)))

def sampled (T : Finset ℕ) (v : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ T, monomial k (v k)

theorem sampled_coeff (T : Finset ℕ) (v : ℕ → ℝ) (k : ℕ) :
    (sampled T v).coeff k = if k ∈ T then v k else 0 := by
  simp [sampled,coeff_monomial,Finsupp.single_apply]

theorem sampled_eval (T : Finset ℕ) (v : ℕ → ℝ) (x : ℝ) :
    (sampled T v).eval x = ∑ k ∈ T, v k * x^k := by
  simp only [sampled,eval_finsetSum,eval_monomial]

theorem sampled_sub (T : Finset ℕ) (v : ℕ → ℝ) : (sampled T v).support ⊆ T := by
  intro k hk
  by_contra hn
  exact (mem_support_iff.mp hk) (by simp [sampled_coeff,hn])

end OrderWindow
end
