import MoPair

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {A B : I → I → ℤ} {J h r : ℤ}
  {x y c : I → ℤ} {v : ℤ}

theorem zero_odd (H : Rows A B h J) (g : Gives A B x y c v) (sc : Sgn c)
    (i : I) : x i + y i ≠ 0 := by
  have f : ∀ j, J * (x j + y j) = -(2*v) :=
    level_sum H x y _ (fun j => by
      have a := g.2.1 j
      have b := g.2.2 j
      omega)
  intro e
  have k := f i
  rw [e,mul_zero] at k
  have hs : ∀ j, y j = -x j := by
    intro j
    have nj := f j
    rw [← k] at nj
    have := (mul_eq_zero.mp nj).resolve_left H.2.2.1
    omega
  have ev : 2 ∣ readout A B x y i := by
    apply Finset.dvd_sum
    intro j _
    rw [hs,mul_neg,← sub_eq_add_neg,← sub_mul]
    apply dvd_mul_of_dvd_left
    obtain ⟨_,_,a,b⟩ := H.1 i j
    omega
  have sg := sc i
  have a := g.2.1 i
  omega

theorem fixed_signs (H : Rows A B h J) (g : Gives A B x y c v) (sc : Sgn c)
    (i : I) :
    |x i| + |y i| = 1 ∧ (x i - y i = 1 ∨ x i - y i = -1) ∧ |J| = 2 * |v| := by
  have f : ∀ j, J * (x j + y j) = -(2*v) :=
    level_sum H x y _ (fun j => by
      have a := g.2.1 j
      have b := g.2.2 j
      omega)
  have all : ∀ j, x j + y j = x i + y i :=
    fun j => mul_left_cancel₀ H.2.2.1 ((f j).trans (f i).symm)
  have ne := zero_odd H g sc i
  have b := g.1 i
  simp only [abs_le] at b
  simp only [abs_eq_max_neg]
  have dne : x i + y i ≠ 2 ∧ x i + y i ≠ -2 := by
    by_contra z
    have a : x = y := by
      funext j
      have := all j
      have q := g.1 j
      simp only [abs_le] at q
      omega
    have q := g.2.1 i
    rw [a] at q
    have t := g.2.2 i
    rw [a] at t
    have := sc i
    omega
  have a := f i
  rcases show x i + y i = 1 ∨ x i + y i = -1 by omega with e | e
  · rw [e,mul_one] at a
    omega
  · rw [e,mul_neg,mul_one] at a
    omega

end SignalPair
