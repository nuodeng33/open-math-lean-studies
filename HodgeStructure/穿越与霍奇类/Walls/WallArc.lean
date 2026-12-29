import WallBudget

noncomputable section
open PowerSeries
namespace FourTests

structure Arc where
  y : PS
  x₁ : PS
  x₂ : PS
  x₃ : PS
  x₄ : PS

def Arc.starts (a : Arc) : Prop :=
  1 ≤ a.y.order ∧ 1 ≤ a.x₁.order ∧ 1 ≤ a.x₂.order ∧ 1 ≤ a.x₃.order ∧ 1 ≤ a.x₄.order

def block (t x : PS) : ℕ∞ := min (t^12).order (x^12).order

def Arc.shared (a : Arc) (t : PS) :=
  (t^4).order + block t a.x₁ + block t a.x₂ + block t a.x₃ + block t a.x₄

def Arc.mono (a : Arc) (t : PS) (h i : Wall) : PS :=
  mark t a.y h * a.x₁^(6 + ax h i).toNat * a.x₂^(6 - ax h i).toNat *
    a.x₃^(6 + ay h i).toNat * a.x₄^(6 - ay h i).toNat

def Arc.xyz (a : Arc) := a.x₁ * a.x₂ * a.x₃ * a.x₄

/-- A common lower bound on the orders of the 71 evaluated generators.
The first 64 are four marked monomials times four binary choices. -/
def Arc.holds (a : Arc) (t : PS) (i : Wall) (q : ℕ) : Prop :=
  (∀ h : Wall, (q : ℕ∞) ≤ a.shared t + (a.mono t h i).order) ∧
  (q : ℕ∞) ≤ ((t^5-a.xyz)^17).order ∧ (q : ℕ∞) ≤ (t^91).order ∧
  (q : ℕ∞) ≤ (a.y^91).order ∧ (q : ℕ∞) ≤ (a.x₁^91).order ∧
  (q : ℕ∞) ≤ (a.x₂^91).order ∧ (q : ℕ∞) ≤ (a.x₃^91).order ∧
  (q : ℕ∞) ≤ (a.x₄^91).order

def Arc.valid (a : Arc) (t : PS) (q : Wall → ℕ) :=
  a.starts ∧ ∀ i, a.holds t i (q i)

def Arc.item (a : Arc) (t : PS) (h i : Wall) (x y z l : PS) : PS :=
  t^4 * x^12 * y^12 * z^12 * l^12 * a.mono t h i

theorem block_lower {t x y : PS} (hy : y = t ∨ y = x) :
    block t x ≤ (y^12).order := by
  rcases hy with rfl|rfl
  · exact min_le_left ..
  · exact min_le_right ..

theorem block_attained (t x : PS) : ∃ y : PS, (y=t ∨ y=x) ∧ (y^12).order = block t x := by
  rcases le_total (t^12).order (x^12).order with h|h
  · exact ⟨t, .inl rfl, (min_eq_left h).symm⟩
  · exact ⟨x, .inr rfl, (min_eq_right h).symm⟩

theorem shared_iff (a : Arc) (t : PS) (h i : Wall) (q : ℕ) :
    (q : ℕ∞) ≤ a.shared t + (a.mono t h i).order ↔
      ∀ x y z l : PS, (x=t ∨ x=a.x₁) → (y=t ∨ y=a.x₂) →
        (z=t ∨ z=a.x₃) → (l=t ∨ l=a.x₄) →
          (q : ℕ∞) ≤ (a.item t h i x y z l).order := by
  simp only [Arc.item, Arc.shared, order_mul]
  constructor
  · intro hq x y z l hx hy hz hl
    exact hq.trans (add_le_add_left (add_le_add (add_le_add (add_le_add
      (add_le_add_right (block_lower hx) _) (block_lower hy))
      (block_lower hz)) (block_lower hl)) _)
  · intro hp
    obtain ⟨x,hx,ex⟩ := block_attained t a.x₁
    obtain ⟨y,hy,ey⟩ := block_attained t a.x₂
    obtain ⟨z,hz,ez⟩ := block_attained t a.x₃
    obtain ⟨l,hl,el⟩ := block_attained t a.x₄
    simpa only [ex,ey,ez,el] using hp x y z l hx hy hz hl

def expense (e p q r s : ℕ) :=
  4*e + 12*min e p + 12*min e q + 12*min e r + 12*min e s

theorem block_value {t x : PS} {e p : ℕ} (ht : t.order = ↑e) (hx : x.order = ↑p) :
    block t x = ↑(12*min e p) := by
  rw [block, pwr ht, pwr hx]
  rcases le_total e p with h|h
  · rw [min_eq_left h, min_eq_left (ENat.natCast_le_natCast.mpr (by omega : 12*e ≤ 12*p))]
  · rw [min_eq_right h, min_eq_right (ENat.natCast_le_natCast.mpr (by omega : 12*p ≤ 12*e))]

def terms (p q r s : ℕ) (h i : Wall) :=
  (6 + ax h i).toNat*p + (6 - ax h i).toNat*q +
  (6 + ay h i).toNat*r + (6 - ay h i).toNat*s

variable {t : PS} {a : Arc} {e p q r s l : ℕ} {h : Wall}

theorem measured (ht : t.order = ↑e)
    (hp : a.x₁.order = ↑p) (hq : a.x₂.order = ↑q)
    (hr : a.x₃.order = ↑r) (hs : a.x₄.order = ↑s)
    (hl : (mark t a.y h).order = ↑l) (i : Wall) :
    a.shared t + (a.mono t h i).order = ↑(expense e p q r s + l + terms p q r s h i) := by
  simp only [Arc.shared, pwr ht, block_value ht hp, block_value ht hq,
    block_value ht hr, block_value ht hs, Arc.mono, order_mul, pwr hp, pwr hq, pwr hr,
    pwr hs, hl, expense, terms, Nat.cast_add, add_assoc]

theorem t_eval (p q r s : ℕ) (h i : Wall) :
    (terms p q r s h i : ℤ) = 6*(p+q+r+s:ℤ) + payoff h (p-q) (r-s) i := by
  obtain ⟨hx,hx',hy,hy'⟩ := bounded h i
  unfold terms payoff
  push_cast
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ 6 + ax h i),
      Int.toNat_of_nonneg (by omega : 0 ≤ 6 - ax h i),
      Int.toNat_of_nonneg (by omega : 0 ≤ 6 + ay h i),
      Int.toNat_of_nonneg (by omega : 0 ≤ 6 - ay h i)]
  ring

end FourTests
