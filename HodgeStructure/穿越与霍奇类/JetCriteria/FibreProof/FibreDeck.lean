import FibreRoots
import FibreTrace

namespace FibreDeck
open FibreRoots
open F

variable {M A B : Type*} [AddCommGroup M] [AddCommGroup A] [AddCommGroup B]

def four (z : F → M) := (z O + z U) + (z Z + z W)

def transfer (r : F → M →+ M) (u : M →+ M) (z : M) :=
  four (fun j => r j (z + u z))

theorem compression (r : F → M →+ M) (u : M →+ M)
    (hr : ∀ j z, r j z = z) (z : M) :
    transfer r u z = (4 : ℕ) • (z + u z) := by
  unfold transfer four
  simp only [hr]
  rw [show (4 : ℕ) = 2*2 by rfl, mul_smul, two_nsmul, two_nsmul]

theorem fullTrace (a : A →+ M) (b : M →+ A) (c : B →+ M) (d : M →+ B)
    (u v : M →+ M) (r₁ r₂ : F → M →+ M) (h : F → Bool)
    (hr : ∀ j z, r₁ j z = z)
    (hh : char h) (hi : ∀ j, h (rot j) = h j)
    (twist : ∀ j z, r₂ j z = if h j then -r₁ j z else r₁ j z)
    (ba : ∀ x, b (a x) = (8 : ℕ) • x)
    (dc : ∀ x, d (c x) = (8 : ℕ) • x)
    (ab : ∀ y, a (b y) = transfer r₁ u y)
    (cd : ∀ y, c (d y) = transfer r₂ v y)
    (ua : ∀ x, u (a x) = a x) (bu : ∀ y, b (u y) = b y)
    (vc : ∀ x, v (c x) = c x) (dv : ∀ y, d (v y) = d y)
    (cross : ∀ y, u (v y) = - v (u y)) :
    (∀ x, b (c (d (a x))) = (32 : ℕ) • x) ∧
    (∀ y, d (a (b (c y))) = (32 : ℕ) • y) := by
  have h₂ (j : F) (z : M) : r₂ j z = z := by
    simp [twist, rotates h hh hi, hr]
  exact FibreTrace.twoWays a b c d u v ba dc
    (fun y => (ab y).trans (compression r₁ u hr y))
    (fun y => (cd y).trans (compression r₂ v h₂ y)) ua bu vc dv cross

end FibreDeck