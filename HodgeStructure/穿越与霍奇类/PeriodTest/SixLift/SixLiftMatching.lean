import SixLiftCubic

namespace SixLift
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

def entry (l₁ l₂ l₃ l₄ l₅ l₆ : ℤ) (i : Fin 90) : ℤ :=
  if i = 0 then l₁ else if i = 1 then l₂ else if i = 2 then l₃
  else if i = 3 then l₄ else if i = 4 then l₅ else if i = 5 then l₆ else 0

/-- Every vanishing integral row in the first six positions is constant on
pairs. This is the needed direction of independence of the pair variables. -/
def FreeRows (p : Fin 90 → Fin 90) (a₁ a₂ a₃ a₄ a₅ a₆ : K) : Prop :=
  ∀ (l₁ l₂ l₃ l₄ l₅ l₆ : ℤ),
    (l₁:K)*a₁ + (l₂:K)*a₂ + (l₃:K)*a₃ + (l₄:K)*a₄ + (l₅:K)*a₅ + (l₆:K)*a₆ = 0 →
    ∀ i, entry l₁ l₂ l₃ l₄ l₅ l₆ (p i) = entry l₁ l₂ l₃ l₄ l₅ l₆ i

theorem odd_support {p : Fin 90 → Fin 90}
    (hi : ∀ i,p (p i) = i) (hf : ∀ i,p i ≠ i)
    (e : ∀ i,entry 1 0 1 0 1 0 (p i) = entry 1 0 1 0 1 0 i) : False := by
  have h (i : Fin 90) (hc : i = 0 ∨ i = 2 ∨ i = 4) :
      p i = 0 ∨ p i = 2 ∨ p i = 4 := by
    have he := e i
    rcases hc with rfl|rfl|rfl <;> norm_num [entry] at he <;> grind
  have h0 := h 0 (by simp)
  have h2 := h 2 (by simp)
  have h4 := h 4 (by simp)
  have i0 := hi 0
  have i2 := hi 2
  have i4 := hi 4
  have f0 := hf 0
  have f2 := hf 2
  have f4 := hf 4
  grind

theorem no_pair {a₁ a₂ a₃ a₄ a₅ a₆ : K} {p : Fin 90 → Fin 90}
    (hi : ∀ i,p (p i) = i) (hf : ∀ i,p i ≠ i)
    (hs : FreeRows p a₁ a₂ a₃ a₄ a₅ a₆)
    (f g : K[X]) (hn : f ≠ 0) :
    cubic (a₁+2*a₄+6*a₃+3*a₆) (a₂-a₅) (a₁+a₃+a₅) * f^2 ≠ g^2 := by
  have ha : a₁+2*a₄+6*a₃+3*a₆ ≠ 0 := by
    intro he
    have hr := hs 1 0 6 2 0 3 (by norm_num; linear_combination he) 0
    have h := hf 0
    norm_num [entry,h] at hr
    grind
  have hh : a₂-a₅ ≠ 0 := by
    intro he
    have hr := hs 0 1 0 0 (-1) 0 (by norm_num; linear_combination he) 1
    have h := hf 1
    norm_num [entry,h] at hr
    grind
  have hw : a₁+a₃+a₅ ≠ 0 :=
    fun he => odd_support hi hf (hs 1 0 1 0 1 0 (by norm_num; exact he))
  exact no_square ha hh hw f g hn

end SixLift
