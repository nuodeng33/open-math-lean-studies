import JetPair

/-! Transfer the Euler and first derivative identities from S to its quotient. -/
namespace SecondJet
open Matrix

variable {ι R S K : Type*} [CommRing R] [CommRing S] [Field K]
  [Algebra K S] [Algebra K R] {d s : ℕ} {t : TraceData K S R d s}

/-- Data of the original equation in the polynomial ring. The Euler coordinates
are scaled by d⁻¹. The hypothesis on linear generators is their constant dual basis. -/
structure JetInput (t : TraceData K S R d s) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  F : S
  h : ι → S
  y : ι → S
  c : ι → ι → S
  e : ι → ℕ
  δ : ι → S →ₗ[K] S
  leib : ∀ i a b, δ i (a*b) = δ i a * b + a * δ i b
  red : ∀ i Q, t.M (δ i F * Q) = t.L (t.π (δ i Q))
  expand : ∀ i, δ i F = ∑ j, c i j * h j
  euler : F = ∑ i, y i * δ i F
  eulerGen : ∀ j, t.π (∑ i, δ i (h j) * y i) = 0
  zero : ∀ j, t.π (h j) = 0
  homog : ∀ j, t.hom (e j) (h j)
  pos : ∀ i, 0 < e i
  bd : ∀ i, e i < d
  sum : (∑ _ : ι, d) = (∑ i, e i) + ∑ i, e i
  jac : (Matrix.of fun j i ↦ t.π (δ i (h j))).det ≠ 0
  dual : ∀ i, e i = 1 → ∃ v : ι → R,
    ∀ j, e j = 1 → (∑ k, t.π (δ k (h j)) * v k) = if j = i then 1 else 0

namespace JetInput

variable [Fintype ι] [DecidableEq ι] (u : JetInput t ι)

def D : Matrix ι ι R := Matrix.of fun j i ↦ t.π (u.δ i (u.h j))
def W : Matrix ι ι R := Matrix.of fun j i ↦ t.π (u.c i j)
def x : ι → R := fun i ↦ t.π (u.y i)
def p : ι → S := fun j ↦ ∑ i, u.c i j * u.y i

theorem sumForm : u.F = ∑ j, u.h j * u.p j := by
  calc
    u.F = ∑ i, u.y i * u.δ i u.F := u.euler
    _ = ∑ i, ∑ j, u.h j * (u.c i j * u.y i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [u.expand, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ac_rfl
    _ = ∑ j, u.h j * u.p j := by
      rw [Finset.sum_comm]
      simp only [p, Finset.mul_sum]

theorem coeff (j : ι) : t.π (u.p j) = (u.W *ᵥ u.x) j := by
  simp only [p, W, x, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul t.π]

theorem contracted : u.D *ᵥ u.x = 0 := by
  funext i
  simpa only [D, x, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul t.π,
    Pi.zero_apply] using u.eulerGen i

theorem differentiated : u.Dᵀ *ᵥ (u.W *ᵥ u.x) = 0 := by
  funext i
  have hg : t.π (u.δ i u.F) = 0 := by
    rw [u.expand]
    simp only [map_sum, map_mul t.π, u.zero, mul_zero, Finset.sum_const_zero]
  rw [u.sumForm] at hg
  simpa only [map_sum, u.leib, map_add t.π, map_mul t.π, u.zero, zero_mul, add_zero,
    u.coeff, Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, Matrix.of_apply,
    Pi.zero_apply] using hg

theorem rows (B : Matrix ι ι R)
    (rep : ∀ i, u.e i + 1 < d → ∀ j P,
      t.L (B i j * t.π P) = t.M (u.h i * u.h j * P)) :
    ∀ i, u.e i + 1 < d → ∀ j, u.D i j = (B * u.W) i j := by
  intro i hi j
  rw [Matrix.mul_apply]
  exact lowerPole t B u.h (u.c j) (u.δ j u.F) (u.δ j) (u.leib j)
    (u.red j) (u.expand j) i (u.zero i) (rep i hi)

theorem secondPole (I : Ideal S) (ker : ∀ p, t.π p = 0 → p ∈ I)
    (triple : ∀ i, u.e i + 1 < d → ∀ j P, t.π P = 0 → t.M (u.h i * u.h j * P) = 0) :
    u.F ∈ I ^ 2 := by
  obtain ⟨B, neg, fix, rep⟩ := pairLow t u.e u.h u.homog triple
  exact inSquare d u.e u.pos u.bd u.sum t.ε t.unit u.D B u.W u.jac neg fix (u.rows B rep)
    u.dual u.x u.contracted u.differentiated I t.π ker u.F u.h u.p (fun i ↦ ker _ (u.zero i))
    u.sumForm u.coeff

end JetInput
end SecondJet
