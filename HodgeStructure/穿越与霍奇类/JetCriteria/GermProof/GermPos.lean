import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

namespace Germ

def e1 : List ℚ → ℚ
 | [] => 0
 | x::l => e1 l + x

def e2 : List ℚ → ℚ
 | [] => 0
 | x::l => e2 l + x * e1 l

def e3 : List ℚ → ℚ
 | [] => 0
 | x::l => e3 l + x * e2 l

theorem elementary (l : List ℚ) (h : ∀ x ∈ l, 0 < x) :
    0 ≤ e1 l ∧ 0 ≤ e2 l ∧ 0 ≤ e3 l ∧
    0 ≤ e1 l ^ 2 - e2 l ∧ 0 ≤ e1 l * e2 l - e3 l ∧
    0 ≤ e2 l ^ 2 - e1 l * e3 l ∧
    (1 ≤ l.length → 0 < e1 l ^ 2 - e2 l) ∧
    (2 ≤ l.length → 0 < e2 l ^ 2 - e1 l * e3 l) := by
  induction l with
  | nil => simp [e1,e2,e3]
  | cons x l ih =>
    have hx : 0 < x := h x (by simp)
    obtain ⟨ha,hb,hc,hn,hp,hq,h1,_⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [e1,e2,e3,List.length_cons]
    have hn' : 0 < (e1 l + x)^2 - (e2 l + x * e1 l) := by
      linarith only [hn,mul_nonneg ha hx.le,sq_pos_of_pos hx]
    have step :
        (e2 l + x * e1 l)^2 - (e1 l + x) * (e3 l + x * e2 l) =
        (e2 l ^ 2 - e1 l * e3 l) + x * (e1 l * e2 l - e3 l) +
          x^2 * (e1 l ^ 2 - e2 l) := by ring
    rw [step]
    refine ⟨by positivity,by positivity,by positivity,hn'.le,?_,?_,fun _ => hn',?_⟩
    · have a : 0 ≤ (e1 l)^2 * x := by positivity
      have b : 0 ≤ e1 l * x^2 := by positivity
      linarith only [hp,a,b]
    · exact add_nonneg (add_nonneg hq (mul_nonneg hx.le hp)) (mul_nonneg (sq_nonneg x) hn)
    · intro h2
      exact add_pos_of_nonneg_of_pos (add_nonneg hq (mul_nonneg hx.le hp))
        (mul_pos (sq_pos_of_pos hx) (h1 (by omega)))

theorem derivatives (l : List ℚ) (h : ∀ x ∈ l, 0 < x) (hl : 2 ≤ l.length) :
    e2 l - e1 l ≠ 0 ∨ e3 l - 2*e2 l + e1 l ≠ 0 := by
  have h' := (elementary l h).2.2.2.2.2.2.2 hl
  by_contra! h0
  have e : e2 l = e1 l := by linarith [h0.1]
  have f : e3 l = e1 l := by linarith [h0.2]
  rw [e,f,sq,sub_self] at h'
  exact lt_irrefl _ h'

end Germ
