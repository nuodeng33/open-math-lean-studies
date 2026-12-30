import SpokeCorner
import CrestProper
import Mathlib.RingTheory.Coprime.Lemmas

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {p q i j : ℕ}

def axis (q : ℕ) : ℤ[X] := X^q+1
def mirror (p q : ℕ) := (p:ℤ[X]) - axis q
def box (p q i j : ℕ) := pair (axis q ^ (i+1)) (mirror p q ^ (j+1))

theorem axis_sum (p q : ℕ) : axis q + mirror p q = (p:ℤ[X]) := by simp [mirror]

theorem stair_plane (p q : ℕ) : pair (axis q) (mirror p q) = stair p q := by
  have hs : pair (axis q) (mirror p q) = pair (axis q) (p:ℤ[X]) := by
    simpa [mirror,sub_eq_add_neg] using rotate (axis q) (p:ℤ[X]) (-1)
  rw [hs,pair,sup_comm]
  rfl

theorem independent (hp : p.Prime) (hq : 0 < q) :
    axis q ≠ 0 ∧ mirror p q ≠ 0 ∧ IsRelPrime (axis q) (mirror p q) := by
  have hh : ¬ (p:ℤ[X]) ∣ axis q := by
    simpa [axis] using does_not_divide hp hq 0
  refine ⟨fun e => hh (by rw [e]; exact dvd_zero _),?_,?_⟩
  · intro e
    apply hh
    rw [← axis_sum p q,e,add_zero]
  · intro d h1 h2
    have h : d ∣ (p:ℤ[X]) := by rw [← axis_sum p q]; exact dvd_add h1 h2
    obtain ⟨t,ht⟩ := h
    rcases (prime_int hp).irreducible.isUnit_or_isUnit ht with hu|hu
    · exact hu
    obtain ⟨z,hz⟩ := h1
    exfalso
    apply hh
    obtain ⟨b,hb⟩ := hu.exists_right_inv
    refine ⟨b*z,?_⟩
    rw [ht,hz,←mul_assoc,mul_assoc d t b,hb,mul_one]

theorem no_scalar (hp : p.Prime) (hq : 0 < q) {a : ℕ} (ha : ¬p ∣ a) :
    (a:ℤ[X]) ∉ stair p q := by
  have he : IsCoprime (p:ℤ[X]) (a:ℤ[X]) := by
    simpa using ((hp.coprime_iff_not_dvd.mpr ha).isCoprime.map (Int.castRingHom ℤ[X]))
  obtain ⟨u,v,hv⟩ := he
  intro hm
  apply proper_stair hp hq
  rw [←hv]
  exact (stair p q).add_mem ((stair p q).mul_mem_left u (first _ _))
    ((stair p q).mul_mem_left v hm)

end
end LocalArity
