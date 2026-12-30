import HeptRead
import Mathlib.Algebra.Polynomial.Div

namespace Heptad
open Polynomial
noncomputable section

theorem first {a b c : P} (h : ok a b c) (z : P) :
    ok (a*z) (b*z) (c*z) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k*z,by simp only [←mul_assoc,←add_mul,hk]⟩

theorem plus {a b c u v w : P} (h : ok a b c) (g : ok u v w) :
    ok (a+u) (b+v) (c+w) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact ⟨k+l,by rw [mul_add F,←hk,←hl];ring⟩

theorem minus {a b c u v w : P} (h : ok a b c) (g : ok u v w) :
    ok (a-u) (b-v) (c-w) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact ⟨k-l,by rw [mul_sub F,←hk,←hl];ring⟩

def AB (a b : P) := ok a b 0
def AC (a c : P) := ok a 0 c
def BC (b c : P) := ok 0 b c

theorem cutA : AC (4-X-2*X^2) (1+3*X-4*X^2) := by
  refine ⟨15-6*X,?_⟩
  unfold U V W F
  ring

theorem cutB : BC (-2-4*X+X^2) (2-3*X+4*X^2) := by
  refine ⟨4-23*X,?_⟩
  unfold U V W F
  ring

theorem linear : BC (3*X+3*X^2) (1+X) := by
  refine ⟨-1-21*X,?_⟩
  unfold U V W F
  ring

theorem split_last {c : P} (h : (3 : ℤ) ∣ c.eval (-1)) :
    ∃ a b p q : P, AC a p ∧ BC b q ∧ p+q=c := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨u,hu⟩ := (show X-C (-1 : ℤ) ∣ c-C (c.eval (-1)) from X_sub_C_dvd_sub_C_eval ..)
  have ha := first cutA (C r)
  have hb := plus (first cutB (C r)) (first linear u)
  rw [zero_mul] at ha
  rw [zero_mul,zero_mul,zero_add] at hb
  refine ⟨_,_,_,_,ha,hb,?_⟩
  rw [hr,map_mul,map_neg,map_one] at hu
  have h3 : C (3 : ℤ) = (3 : P) := by norm_num
  rw [h3] at hu
  linear_combination -hu

end
end Heptad
