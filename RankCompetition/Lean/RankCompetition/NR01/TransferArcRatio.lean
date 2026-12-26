module

public import RankCompetition.NR01.TransferArcProducts
public import RankCompetition.NR01.TransferOddMap

/-! Carry a companion value along a path of odd length by
multiplying two odd pieces and dividing by the intermediate
edge. This uses algebraic conjugation only on slack entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Polynomial
open scoped Classical

namespace RankCompetition.NR01.Transfer

namespace OddPower

lemma Rel.cancel {n k : ℕ} {a b x y : ℝ} (h : Rel n k (x*a) (y*b))
    (g : Rel n k a b) (hb : b ≠ 0) : Rel n k x y := by
  obtain ⟨P,Q,h₁,h₂,h₃⟩ := h
  obtain ⟨U,V,g₁,g₂,g₃⟩ := g
  refine ⟨P*V,U*Q,?_,?_,?_⟩
  · rw [map_mul,map_mul,h₁,g₁,Complex.ofReal_mul];ring
  · rw [map_mul,map_mul,h₂,g₂,Complex.ofReal_mul];ring
  rw [map_mul,g₂]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) g₃) h₃

end OddPower

namespace Arc
open OddPower

variable {n : ℕ} {a b c d u v w : ℝ}

def ratio (n : ℕ) (a u : ℝ) := Rel n 2 a (-4*cos (theta n)*a*u)

lemma ratio.entry (ho : Odd n) (hn : 3 ≤ n) {i j : Fin n} {x : ℝ}
    (he : slack n i j = cos (theta n) - cos x) :
    ratio n (slack n i j) (gain n x) := by
  obtain ⟨P,hp,hq⟩ := slack_polynomial ho i j
  refine ⟨P,1+1,?_,?_,by rw [map_add,map_one];norm_num⟩
  · rw [hp,map_add,map_one]
    ring
  have hh : -4*cos (theta n)*slack n i j*gain n x =
      -2*slack n i j*companion n i j := by
    rw [gain,companion,he]
    have hc := (Odd.Gon.cos_pos hn).ne'
    field_simp
    ring
  rw [hq,map_add,map_one,hh]
  push_cast
  ring

lemma ratio.eq (ho : Odd n) (hn : 3 ≤ n) (hx : a ≠ 0)
    (h : ratio n a u) (g : ratio n a v) : u = v :=
  mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (Odd.Gon.cos_pos hn).ne') hx)
    (Rel.transfer h g ho.pos (Nat.coprime_two_left.mpr ho) rfl)

lemma ratio.next (hn : 3 ≤ n)
    (h₁ : ratio n (a*b) u) (h₂ : ratio n (b*c) v) (h₃ : ratio n (c*d) w)
    (hb : 0 < b*c) (hv : 0 < v) : ratio n (a*d) (u*w/v) := by
  have he := Rel.mul h₁ h₃
  unfold ratio
  refine Rel.cancel ?_ h₂ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (Odd.Gon.cos_pos hn).ne') hb.ne') hv.ne')
  convert he using 1
  · ring
  field_simp

end Arc
end RankCompetition.NR01.Transfer
