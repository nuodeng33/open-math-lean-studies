import MatrixFormal.Frontier.PermanentRestriction

/-! A projection reformulation of the full Rademacher zero-permanent problem.
Even one row making the permanent zero contributes at least 2^{-N} to the
conditional probability. This factor disappears at the superexponential
scale, although it matters for an ordinary exponential bound. -/
namespace PermanentTarget

open Finset Filter

abbrev SignRow (n : ℕ) := Fin (n+1) → Bool
abbrev Prefix (n : ℕ) := Fin n → SignRow n

/-- Splitting off one row is a bijection on the entire uniform sign cube. -/
def join (n : ℕ) : Prefix n × SignRow n ≃ (Fin (n+1) → SignRow n) where
  toFun p := Fin.cases p.2 p.1
  invFun a := (fun i => a i.succ, a 0)
  left_inv := by intro p; rfl
  right_inv := by intro a; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def zeroPairs (n : ℕ) : Finset (Prefix n × SignRow n) := Finset.univ.filter fun p =>
  Matrix.permanent (fun i j => PermanentRestriction.sign (join n p i j)) = 0

def completable (n : ℕ) : Finset (Prefix n) := (zeroPairs n).image Prod.fst

theorem completion_iff (n : ℕ) (p : Prefix n) : p ∈ completable n ↔
    ∃ s : SignRow n, Matrix.permanent
      (fun i j => PermanentRestriction.sign (join n (p,s) i j)) = 0 := by
  constructor
  · intro h
    obtain ⟨⟨t,s⟩, hts, rfl⟩ := Finset.mem_image.mp h
    exact ⟨s, (Finset.mem_filter.mp hts).2⟩
  · rintro ⟨s, h⟩
    exact Finset.mem_image.mpr ⟨(p,s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem count_bounds (n : ℕ) :
    (completable n).card ≤ (zeroPairs n).card ∧
      (zeroPairs n).card ≤ (completable n).card * 2^(n+1) := by
  refine ⟨Finset.card_image_le, ?_⟩
  have sub : zeroPairs n ⊆ (completable n) ×ˢ (Finset.univ : Finset (SignRow n)) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hx, Finset.mem_univ _⟩
  simpa [Fintype.card_pi, SignRow] using Finset.card_le_card sub

noncomputable def zeroProb (n : ℕ) : ℝ :=
  (zeroPairs n).card / ((Fintype.card (Prefix n) : ℝ) * (2:ℝ)^(n+1))

noncomputable def completionProb (n : ℕ) : ℝ :=
  (completable n).card / (Fintype.card (Prefix n) : ℝ)

theorem probability_bounds (n : ℕ) : zeroProb n ≤ completionProb n ∧
    completionProb n ≤ (2:ℝ)^(n+1) * zeroProb n := by
  have hp : 0 < (Fintype.card (Prefix n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht : 0 < (2:ℝ)^(n+1) := by positivity
  have h₁ : ((completable n).card : ℝ) ≤ (zeroPairs n).card := by
    exact_mod_cast (count_bounds n).1
  have h₂ : ((zeroPairs n).card : ℝ) ≤ (completable n).card * (2:ℝ)^(n+1) := by
    exact_mod_cast (count_bounds n).2
  unfold zeroProb completionProb
  constructor
  · rw [← div_div]
    rw [div_right_comm]
    apply (div_le_div_iff_of_pos_right hp).mpr
    exact (div_le_iff₀ ht).mpr h₂
  · rw [← div_div]
    have e (x : ℝ) : (2:ℝ)^(n+1) * (x / Fintype.card (Prefix n) / 2^(n+1)) =
        x / Fintype.card (Prefix n) := by field_simp
    rw [e]
    exact (div_le_div_iff_of_pos_right hp).mpr h₁

/-- At order N=n+1 the probability is eventually at most b^N, for every b>0. -/
def superExp (p : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ n in atTop, p n ≤ b^(n+1)

theorem full_target_iff_no_completion : superExp zeroProb ↔ superExp completionProb := by
  constructor
  · intro h b hb
    filter_upwards [h (b/2) (by positivity)] with n hn
    calc completionProb n ≤ (2:ℝ)^(n+1) * zeroProb n := (probability_bounds n).2
         _ ≤ (2:ℝ)^(n+1) * (b/2)^(n+1) := mul_le_mul_of_nonneg_left hn (by positivity)
         _ = b^(n+1) := by rw [← mul_pow]; congr 1; ring
  · intro h b hb
    filter_upwards [h b hb] with n hn
    exact (probability_bounds n).1.trans hn

#print axioms full_target_iff_no_completion
end PermanentTarget
