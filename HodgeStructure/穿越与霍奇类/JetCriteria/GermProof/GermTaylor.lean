import GermPos
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.FieldSimp

namespace Germ

/-- Coefficients through degree three in the exponent variable. -/
structure Jet where
  c₀ : ℚ
  c₁ : ℚ
  c₂ : ℚ
  c₃ : ℚ

def Jet.step (a : ℚ) (v : Jet) : Jet :=
  ⟨a*v.c₀, a*v.c₁ + (1-a)*v.c₀, a*v.c₂ + (1-a)*(v.c₁-v.c₀),
       a*v.c₃ + (1-a)*(v.c₂-v.c₁+v.c₀)⟩

def PF : List ℚ → Jet
 | [] => ⟨1,0,0,0⟩
 | x::l => (PF l).step x

def factors (l : List ℚ) := l.map fun a => (1-a)/a

def scaled (u : List ℚ) (p : ℚ) : Jet :=
  ⟨p, p * e1 u, p * (e2 u - e1 u), p * (e3 u - 2*e2 u + e1 u)⟩

theorem scale_step (u : List ℚ) (x p : ℚ) (hx : 0 < x) :
    (scaled u p).step x = scaled (((1-x)/x)::u) (x*p) := by
  simp only [Jet.step,scaled,e1,e2,e3,Jet.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem expand (l : List ℚ) (h : ∀ x ∈ l, 0 < x) :
    PF l = scaled (factors l) l.prod := by
  induction l with
  | nil => simp [PF,scaled,factors,e1,e2,e3]
  | cons x l ih =>
    rw [PF,ih (fun y hy => h y (by simp [hy])),scale_step _ _ _ (h x (by simp)),
        List.prod_cons]
    rfl

theorem regular (l : List ℚ) (h : ∀ x ∈ l, 0 < x ∧ x < 1) (hl : 2 ≤ l.length) :
    (PF l).c₂ ≠ 0 ∨ (PF l).c₃ ≠ 0 := by
  have h' : ∀ x ∈ l, 0 < x := fun x hx => (h x hx).1
  have hp : l.prod ≠ 0 := (List.prod_pos h').ne'
  have hu : ∀ u ∈ factors l, 0 < u := by
    intro u h₁
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h₁
    exact div_pos (sub_pos.mpr (h x hx).2) (h x hx).1
  rw [expand l h']
  exact (derivatives _ hu (by simpa [factors] using hl)).imp (mul_ne_zero hp) (mul_ne_zero hp)

end Germ
