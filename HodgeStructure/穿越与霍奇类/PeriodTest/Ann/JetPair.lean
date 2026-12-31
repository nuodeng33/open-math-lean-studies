import JetSquare
import Mathlib.Algebra.Algebra.Bilinear

/-! Actual second-pole functionals induce the low rows by perfect duality. -/
namespace SecondJet
open Matrix

variable {ι R S K : Type*} [CommRing R] [CommRing S] [Field K]
  [Algebra K S] [Algebra K R]

/-- The algebraic inputs from the graded Artinian quotient and its socle trace.
The degree predicate concerns polynomials in S. -/
structure TraceData (K S R : Type*) [Field K] [CommRing S] [CommRing R]
    [Algebra K S] [Algebra K R] (d s : ℕ) where
  π : S →+* R
  ε : R →+* R
  unit : ∀ b, ε b = b → b ≠ 0 → IsUnit b
  L : R →ₗ[K] K
  M : S →ₗ[K] K
  hom : ℕ → S → Prop
  mul : ∀ a b p q, hom a p → hom b q → hom (a+b) (p*q)
  support : ∀ k P, hom k P → k ≠ s+d → M P = 0
  dual : ∀ t : S →ₗ[K] K, (∀ P, π P = 0 → t P = 0) →
    ∃ b, ∀ P, L (b * π P) = t P
  sep : ∀ b c, (∀ k, k ≤ s → ∀ P, hom k P → L (b * π P) = L (c * π P)) → b = c
  socle : ∀ b P, hom s P → ε b * π P = b * π P
  lower : ∀ b k P, hom k P → k < s → L (ε b * π P) = 0

variable {d s : ℕ} (t : TraceData K S R d s)

theorem representative (a b : S)
    (triple : ∀ P, t.π P = 0 → t.M (a*b*P) = 0) :
    ∃ v, ∀ P, t.L (v * t.π P) = t.M (a*b*P) := by
  exact t.dual (t.M.comp (LinearMap.mul K S (a*b))) triple

theorem degreeNeg (a b : S) (i j : ℕ) (ha : t.hom i a) (hb : t.hom j b)
    (v : R) (rep : ∀ P, t.L (v * t.π P) = t.M (a*b*P)) (lt : i + j < d) :
    v = 0 := by
  refine t.sep v 0 ?_
  intro k hk P hp
  rw [rep, t.support _ _ (t.mul _ _ _ _ (t.mul _ _ _ _ ha hb) hp) (by omega),
    zero_mul, map_zero]

theorem degreeFix (a b : S) (i j : ℕ) (ha : t.hom i a) (hb : t.hom j b)
    (v : R) (rep : ∀ P, t.L (v * t.π P) = t.M (a*b*P)) (eq : i + j = d) :
    t.ε v = v := by
  refine t.sep _ _ ?_
  intro k hk P hp
  rcases lt_or_eq_of_le hk with hl | he
  · rw [t.lower _ _ _ hp hl, rep,
      t.support _ _ (t.mul _ _ _ _ (t.mul _ _ _ _ ha hb) hp) (by omega)]
  · subst k
    rw [t.socle v P hp]

theorem pairLow (e : ι → ℕ) (h : ι → S) (hh : ∀ i, t.hom (e i) (h i))
    (triple : ∀ i, e i + 1 < d → ∀ j P, t.π P = 0 → t.M (h i * h j * P) = 0) :
    ∃ B : Matrix ι ι R, (∀ i j, e i + e j < d → B i j = 0) ∧
      (∀ i j, e i + e j = d → t.ε (B i j) = B i j) ∧
      (∀ i, e i + 1 < d → ∀ j P, t.L (B i j * t.π P) = t.M (h i * h j * P)) := by
  classical
  have aux : ∀ i j, ∃ b : R, (e i + e j < d → b = 0) ∧
      (e i + e j = d → t.ε b = b) ∧
      (e i + 1 < d → ∀ P, t.L (b * t.π P) = t.M (h i * h j * P)) := by
    intro i j
    by_cases hi : e i + 1 < d
    · obtain ⟨b, hb⟩ := representative t (h i) (h j) (triple i hi j)
      exact ⟨b, degreeNeg t _ _ _ _ (hh i) (hh j) b hb,
        degreeFix t _ _ _ _ (hh i) (hh j) b hb, fun _ ↦ hb⟩
    · exact ⟨0, fun _ ↦ rfl, fun _ ↦ map_zero _, fun hlt ↦ (hi hlt).elim⟩
  let B := Matrix.of fun i j ↦ Classical.choose (aux i j)
  exact ⟨B, fun i j ↦ (Classical.choose_spec (aux i j)).1,
    fun i j ↦ (Classical.choose_spec (aux i j)).2.1,
    fun i hi j ↦ (Classical.choose_spec (aux i j)).2.2 hi⟩

variable [Fintype ι]

theorem lowerPole (B : Matrix ι ι R) (h : ι → S) (c : ι → S) (g : S)
    (δ : S →ₗ[K] S) (leibniz : ∀ a b, δ (a*b) = δ a * b + a * δ b)
    (red : ∀ Q, t.M (g * Q) = t.L (t.π (δ Q)))
    (expand : g = ∑ j, c j * h j)
    (i : ι) (zero : t.π (h i) = 0)
    (rep : ∀ j P, t.L (B i j * t.π P) = t.M (h i * h j * P)) :
    t.π (δ (h i)) = ∑ j, B i j * t.π (c j) := by
  refine t.sep _ _ ?_
  intro _ _ P _
  calc
    t.L (t.π (δ (h i)) * t.π P) = t.L (t.π (δ (h i * P))) := by
      rw [leibniz, map_add, map_mul t.π, map_mul t.π, zero, zero_mul, add_zero]
    _ = t.M (g * (h i * P)) := (red _).symm
    _ = ∑ j, t.M (h i * h j * (c j * P)) := by
      rw [expand, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg t.M (by ac_rfl)
    _ = t.L ((∑ j, B i j * t.π (c j)) * t.π P) := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← rep, map_mul t.π, mul_assoc]

end SecondJet
