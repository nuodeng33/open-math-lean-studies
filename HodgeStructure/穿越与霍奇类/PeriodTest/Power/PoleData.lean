import PoleWords

/-! Isolate the geometric inputs. No conclusion about powers of the source
subsystem is assumed at the high orders. -/
namespace PolePowers
open scoped Pointwise
variable {S : Type*} [CommRing S]

structure Probe (S : Type*) [CommRing S] where
  d : ℕ
  n : ℕ
  l : ℕ
  k : ℕ
  c : ℕ
  s : ℕ
  m : ℕ
  L : ℕ
  w : S → ℕ
  one : w 1 = 0
  prod : ∀ x y, w (x*y) ≤ w x + w y
  form : S → Prop
  formOne : form 1
  formProd : ∀ x y, form x → form y → form (x*y)
  E : ℕ → Ideal S
  theta : Set S
  grad : Set S
  D : Set (S → S)
  leib : ∀ δ ∈ D, ∀ x y, δ (x*y) = δ x * y + x * δ y
  Cut : Set S → Prop
  cutsPow : ∀ B, Cut B → ∀ t : ℕ, 0 < t → Cut (B ^ t)
  vary : ∀ r, 1 ≤ r → ∀ x ∈ E (r-1), ∀ y ∈ E (r-1),
    theta ⊆ (colonBy (E r) (x*y) : Set S)
  lower : ∀ r, 1 ≤ r → ∀ x ∈ E (r-1),
    (∀ δ ∈ D, δ x ∈ E (r-1)) → grad ⊆ (colonBy (E r) x : Set S)
  hilbert : ∀ r, 1 ≤ r → ∀ p, form p → w p ≤ 2*r*L →
    theta ⊆ (colonBy (E r) p : Set S) →
    ∃ B : Set S, Cut B ∧ (∀ x ∈ B, w x ≤ r*L) ∧ B ⊆ (colonBy (E r) p : Set S)
  top : ∀ r, 1 ≤ r → ∀ p, form p → w p ≤ 2*r*L → p ∉ E r →
    ∃ z, form z ∧ w z + w p + m = (n+r+1)*d ∧ z*p ∉ E r
  vanish : ∀ B : Set S, Cut B → ∀ b, (∀ x ∈ B, w x ≤ b) → ∀ z, form z →
    (n+l+1)*(d+s) + k*b + c < w z → z ∈ Ideal.span (B ∪ grad)

namespace Probe

variable (p : Probe S)

theorem productForm (A : Set S) (ha : ∀ x ∈ A, p.form x)
    (r : ℕ) (z : S) (hz : z ∈ A ^ r) : p.form z := by
  induction r generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    exact hz.symm ▸ p.formOne
  | succ r ih =>
    rw [pow_succ] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    exact p.formProd x y (ih x hx) (ha y hy)

def Budget : Prop :=
  ∀ r, p.l < r →
  (p.n+p.l+1)*(p.d+p.s) + p.k*(r*p.L) + p.c + 2*r*p.L + p.m < (p.n+r+1)*p.d

theorem detects (bud : p.Budget) (r : ℕ) (hr : p.l < r)
    (x : S) (hx : p.form x) (low : p.w x ≤ 2*r*p.L)
    (grad : p.grad ⊆ (colonBy (p.E r) x : Set S)) (B : Set S)
    (cut : p.Cut B) (bound : ∀ z ∈ B, p.w z ≤ r*p.L)
    (testB : B ⊆ (colonBy (p.E r) x : Set S)) : x ∈ p.E r := by
  by_contra bad
  obtain ⟨z, hz, deg, fail⟩ := p.top r (by omega) x hx low bad
  have big := bud r hr
  have hmem := p.vanish B cut (r*p.L) bound z hz (by omega)
  exact fail (test.mp (Ideal.span_le.mpr (Set.union_subset testB grad) hmem))

end Probe
end PolePowers
