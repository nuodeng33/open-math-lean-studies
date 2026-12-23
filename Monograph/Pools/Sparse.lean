module

public import Pools.Layer

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J I A Ω T S : Type} [Fintype Ω] [Fintype T] [Fintype S]
  [Fintype A] {top : Bool} {w b c : ℝ} {n : ℕ}

/-- A uniform bound over all tests on at most n distinct entries. The
constant c counts the comparison factor once per demanded entry. -/
def Sparse (n : ℕ) (w c : ℝ) (Y : S → ℕ) (X : Ω → A → ℕ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ n →
    ∀ e : I → A, Function.Injective e →
      ∀ (φ : (I → ℕ) → ℝ) (B : ℝ), Resilient Y φ B w →
        (𝔼 x, φ (X x ∘ e)) ≤ c^Fintype.card I * B

variable {X : Ω → A → ℕ} {Y : S → ℕ} {Z : T → J → ℕ}

theorem base [Nonempty Ω] (x : A → ℕ) (next : Layer top b (fun _ : Ω => x) Z)
    (n : ℕ) (w : ℝ) (pos : 0 ≤ b) : Sparse n w b (doubled x) Z := by
  intro I _ _ _ e inj φ B test
  apply (next I e inj φ test.nonneg).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bound (p : I × Bool → A) :
      guarded top p (𝔼 _ : Ω, φ (together p x)) ≤ φ (together p x) := by
    rw [Fintype.expect_const]
    exact guarded_le _ (test.nonneg _)
  apply (avg_mono bound).trans
  have eq : (𝔼 p : I × Bool → A, φ (together p x)) =
      𝔼 q : I → Bool → A, φ (doubled x ∘ q) :=
    Fintype.expect_equiv (Equiv.curry I Bool A) _ _ (fun _ => rfl)
  exact eq.trans_le test.empty

variable [DecidableEq A]

def restrict {I : Type} [Fintype I] (p : I → A) : I → ↥(univ.image p) :=
  fun i => ⟨p i,mem_image_of_mem _ (mem_univ _)⟩

omit [Fintype A] in
lemma restriction_loss [Fintype I] (p : I → A) :
    loss (restrict p) = loss p := by
  have eq : univ.image (restrict p) = univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨a,ha⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [loss,eq,card_univ,Fintype.card_coe]
  rfl

omit [Fintype A] in
theorem Sparse.collisions [Nonempty S] [Fintype I] [DecidableEq I]
    (old : Sparse n w c Y X) (cw : 1 ≤ c) (ww : 1 ≤ w)
    (arity : 2*Fintype.card I ≤ n)
    {φ : (I → ℕ) → ℝ} {B : ℝ} (test : Resilient (doubled Y) φ B w)
    (p : I × Bool → A) :
    (𝔼 x, φ (together p (X x))) ≤ c^(2*Fintype.card I)*(B*(w^2)^loss p) := by
  have le : Fintype.card ↥(univ.image p) ≤ 2*Fintype.card I := by
    rw [Fintype.card_coe,mul_comm]
    simpa only [card_univ,Fintype.card_prod,Fintype.card_bool] using
      (card_image_le (s := univ) (f := p))
  have h := old _ (le.trans arity) Subtype.val Subtype.val_injective _ _
    (test.pull ww (restrict p))
  rw [restriction_loss] at h
  have := test.positive
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ cw le) (by positivity))

end
end MultiplicationBudget.Pools
