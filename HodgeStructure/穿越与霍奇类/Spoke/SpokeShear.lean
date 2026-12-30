import SpokeNumber
import CrestCost

namespace LocalArity
open Finset Polynomial
noncomputable section

section
variable {R : Type*} [CommRing R] {x y : R}

theorem shear_pair (x y c : R) : pair (x+y*c) y = pair x y := by
  have hs (u v : R) : pair u v = pair v u := sup_comm _ _
  rw [hs,rotate,hs]

theorem shear_prime (hr : IsRelPrime x y) (c : R) : IsRelPrime (x+y*c) y := by
  intro d hd he
  exact hr ((dvd_add_left (dvd_mul_of_dvd_left he c)).mp hd) he

theorem shear_nonzero (hr : IsRelPrime x y) {I : Ideal R} (hI : (1:R) ∉ I)
    (hy : y ∈ I) (c : R) : x + y*c ≠ 0 := by
  intro hx
  have hu := shear_prime hr c (d := y) (by rw [hx]; exact dvd_zero _) (dvd_refl _)
  exact hI (I.mem_of_dvd hu.dvd hy)
end

variable {p q i j n d : ℕ}

def shifted_base (p q i j d : ℕ) (c : ℤ[X]) :=
  powers (axis q^(i+1) + mirror p q^(j+1)*c) (mirror p q^(j+1)) d

theorem shear_content (hp : p.Prime) (hq : 0 < q) (ho : Odd p) (hd : 0 < d)
    (hc : d * max (i+1) (j+1) + i+j ≤ n) (c : ℤ[X]) :
    coefficients (relations (shifted_base p q i j d c) (law (q*p^n))) = box p q i j := by
  obtain ⟨_,_,hr⟩ := independent hp hq
  have he : IsRelPrime (axis q^(i+1)) (mirror p q^(j+1)) := hr.pow
  have hm : mirror p q^(j+1) ∈ stair p q := by
    rw [←stair_plane]
    exact (pair _ _).pow_mem_of_mem (second _ _) _ (Nat.succ_pos _)
  have hx := shear_nonzero he (proper_stair hp hq) hm c
  have h0 := sign_depth ho n q
  rw [←stair_plane] at h0
  have hw := h0.trans (grid _ _ (Nat.succ_pos i) (Nat.succ_pos j)
    (d := d) (by change d * max (i+1) (j+1) + (i+1) + (j+1) ≤ n+1+1; omega))
  have hx' := shear_pair (axis q^(i+1)) (mirror p q^(j+1)) c
  rw [←hx'] at hw
  rw [shifted_base,rel_content hx (shear_prime he c) hd hw,hx']
  rfl

end
end LocalArity
