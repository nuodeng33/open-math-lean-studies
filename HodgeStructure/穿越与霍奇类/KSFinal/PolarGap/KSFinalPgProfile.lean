import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KSFinal
namespace PolarGap

variable {g : ℕ}

/-- Two nondecreasing ranks. The second can be much larger than
    the first. A long enough separation at equal projected rank
    forces an endpoint for an indecomposable object. -/
structure Profile where
  rank : ℕ
  degree : ℕ
  delay : ℕ
  space : ℕ
  visible : ℤ→ℕ
  projection : ℤ→ℕ
  good : ℤ→Prop
  start : ℤ
  nonzero : 0<rank
  positive : 0<degree
  before : visible start=0
  after : 0<visible (start+1)
  visible_le : ∀ t,visible t≤rank
  monotone : Monotone visible
  increasing : Monotone projection
  upper : ∀ t,projection t≤degree*visible t
  lower : ∀ t,degree*visible t≤projection (t+delay)
  endpoint : ∀ u v,good u→good v→u+space≤v→projection u=projection v→
    projection u=0 ∨ projection u=degree*rank

def dense (P : Profile) (g : ℕ) := ∀ t : ℤ, ∃ u,t≤u ∧ u≤t+g ∧ P.good u

def width (P : Profile) (g : ℕ) := P.delay+P.space+2*g

variable {P : Profile}

theorem sandwich {t u v z : ℤ} (h : t+P.delay≤u) (h' : u≤v) (h'' : v≤z)
    (he : P.visible z=P.visible t) :
    P.projection u=P.degree*P.visible t ∧ P.projection v=P.degree*P.visible t := by
  have h1 := (P.lower t).trans (P.increasing h)
  have h2 := P.increasing h'
  have h3 := P.increasing h''
  have h4 := P.upper z
  rw [he] at h4
  omega

theorem jumps (h : dense P g) {t : ℤ} (h0 : 0<P.visible t) (ht : P.visible t<P.rank) :
    P.visible t<P.visible (t+width P g) := by
  by_contra! hn
  have he := le_antisymm hn (P.monotone (by omega : t≤t+width P g))
  obtain ⟨u,h1,h2,hu⟩ := h (t+P.delay)
  obtain ⟨v,h3,h4,hv⟩ := h (u+P.space)
  have hz : v≤t+width P g := by unfold width; omega
  have hs := sandwich h1 (by omega : u≤v) hz he
  have hx := P.endpoint _ _ hu hv h3 (hs.1.trans hs.2.symm)
  rw [hs.1] at hx
  have := Nat.mul_pos P.positive h0
  have := Nat.mul_lt_mul_of_pos_left ht P.positive
  omega

end PolarGap
end KSFinal
