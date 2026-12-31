import CollisionOrbit
import Mathlib.Tactic.Abel

/-! Transfer to the three special lines is the geometric hypothesis. The
generic and specialized Abel–Jacobi targets may be different groups. -/

namespace Collision.Triangle
open Collision.Orbit
variable {A B W W' : Type*} [Fintype A] [Fintype B]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup W'] [Module ℚ W']

theorem three_special (X Y Z Q : W') (m : ℕ)
    (h₁ : m • X = -Q) (h₂ : m • Y = -Q) (h₃ : m • Z = -Q)
    (hsum : X + Y + Z = 0) : Q = 0 := by
  have h : 3 • (-Q) = 3 • (0 : W') := by
    calc
      _ = -Q + -Q + -Q := by abel
      _ = m • (X+Y+Z) := by rw [nsmul_add, nsmul_add, h₁,h₂,h₃]
      _ = _ := by rw [hsum,smul_zero,smul_zero]
  exact neg_eq_zero.mp (nat_cancel (by decide : 3 ≠ (0 : ℕ)) h)

theorem common_value (D : A → W) (P : W) (n m : ℕ) (hn : n ≠ 0)
    (hc : Fintype.card A = n*m) (hs : ∑ i, D i = -(n • P))
    (same : ∀ i j, D i = D j) (x : A) : m • D x = -P := by
  apply nat_cancel hn
  rw [← mul_smul,← hc, ← Finset.card_univ, ← Finset.sum_const,
      Finset.sum_congr rfl (fun i _ => same x i), hs, smul_neg]

theorem not_constant (D : A → W) (P : W) (n m : ℕ) (hn : n ≠ 0)
    (hc : Fintype.card A = n*m) (hs : ∑ i, D i = -(n • P))
    (X Y Z Q : W') (ht : X + Y + Z = 0) (hq : Q ≠ 0)
    (specialize : (∀ i, m • D i = -P) → m • X = -Q ∧ m • Y = -Q ∧ m • Z = -Q) :
    ∃ i j, D i ≠ D j := by
  by_contra hn'
  have same (i j : A) : D i = D j := by
    exact by_contradiction fun h => hn' ⟨i,j,h⟩
  obtain ⟨h₁,h₂,h₃⟩ := specialize (common_value D P n m hn hc hs same)
  exact hq (three_special X Y Z Q m h₁ h₂ h₃ ht)

theorem bicubic_nonconstant (D : A → W) (P : W)
    (hc : Fintype.card A = 189) (hs : ∑ i, D i = -(27 • P))
    (X Y Z Q : W') (ht : X + Y + Z = 0) (hq : Q ≠ 0)
    (specialize : (∀ i, 7 • D i = -P) → 7 • X = -Q ∧ 7 • Y = -Q ∧ 7 • Z = -Q) :
    ∃ i j, D i ≠ D j :=
  not_constant D P 27 7 (by decide) hc hs X Y Z Q ht hq specialize

variable {G : Type*} [Group G] [Fintype G] [MulAction G A] [MulAction G B]

/-- A relation invariant under the common permutation group must be a
multiple of the difference between the two orbit sums. -/
theorem kernel (D : A → W) (E : B → W) (a : A → ℚ) (b : B → ℚ)
    (trA : ∀ x y : A, ∃ g : G, g • x = y)
    (trB : ∀ x y : B, ∃ g : G, g • x = y)
    (twoA : ∀ j x y : A, x ≠ j → y ≠ j → ∃ g : G, g • j = j ∧ g • x = y)
    (twoB : ∀ j x y : B, x ≠ j → y ≠ j → ∃ g : G, g • j = j ∧ g • x = y)
    (cross : ∀ i j : A, ∀ x y : B, ∃ g : G, g • i = j ∧ g • x = y)
    (hd : ∃ x y, D x ≠ D y) (he : ∃ x y, E x ≠ E y)
    (ht : ∑ i, D i = ∑ j, E j) (hn : ∑ i, D i ≠ 0)
    (stable : (∑ i, a i • D i) + (∑ i, b i • E i) = 0 →
       ∀ g : G, (∑ i, a i • D (g • i)) + (∑ i, b i • E (g • i)) = 0) :
    (∑ i, a i • D i) + (∑ i, b i • E i) = 0 ↔
         ∃ q : ℚ, (∀ i, a i = q) ∧ (∀ j, b j = -q) := by
  constructor
  · intro rel
    have hA := coefficients D E a b trA twoA (fun j => cross j j) hd (stable rel)
    have hB := coefficients E D b a trB twoB
      (fun j x y => by
        obtain ⟨g,hg,hj⟩ := cross x y j j
        exact ⟨g,hj,hg⟩) he (fun g => by rw [add_comm]; exact stable rel g)
    obtain ⟨x,_,_⟩ := hd
    obtain ⟨y,_,_⟩ := he
    have ea (i : A) : a i = a x := hA i x
    have eb (j : B) : b j = b y := hB j y
    have eq : (a x) • (∑ i, D i) + (b y) • (∑ i, D i) = 0 := by
      rw [Finset.smul_sum, ht, Finset.smul_sum]
      simpa only [ea,eb] using rel
    have e : b y = -(a x) := by
      apply smul_left_injective ℚ hn
      change b y • (∑ i, D i) = (-a x) • (∑ i, D i)
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq)
    exact ⟨a x,ea,fun j => (eb j).trans e⟩
  · rintro ⟨q,ha,hb⟩
    simp only [ha,hb,← Finset.smul_sum,ht]
    rw [neg_smul,add_neg_cancel]

end Collision.Triangle
