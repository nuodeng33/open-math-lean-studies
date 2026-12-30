import SpokePlane

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {p q i j : ℕ}

theorem box_low {R : Type*} [CommRing R] (x y : R) (i j : ℕ) :
    (x+y)^(i+j+1) ∈ pair (x^(i+1)) (y^(j+1)) := by
  have h := grid x y (Nat.succ_pos i) (Nat.succ_pos j)
    (n := i+j+1) (d := 0) (by omega)
  rw [Nat.zero_add,pow_one] at h
  exact h (Ideal.pow_mem_pow ((pair x y).add_mem (first _ _) (second _ _)) _)

theorem exact_order (hp : p.Prime) (hq : 0 < q) (hu : ¬ p ∣ (i+j).choose i) :
    (p:ℤ[X])^(i+j+1) ∈ box p q i j ∧ (p:ℤ[X])^(i+j) ∉ box p q i j := by
  have h1 := box_low (axis q) (mirror p q) i j
  rw [axis_sum] at h1
  refine ⟨h1,fun e => ?_⟩
  have h2 := border (axis q) (mirror p q) i j
  rw [axis_sum] at h2
  have h3 := (box p q i j).sub_mem e h2
  rw [sub_sub_cancel] at h3
  obtain ⟨hx,hy,hr⟩ := independent hp hq
  have h4 := (corner (i:=i) (j:=j) hx hy hr).mp h3
  rw [stair_plane] at h4
  exact no_scalar hp hq hu h4

theorem doubled_weights (hp : p.Prime) (hq : 0 < q) {n d : ℕ} (ho : Odd p) (hd : 0 < d)
    (hc : d * max (i+1) (j+1) + i + j ≤ n) :
    coefficients (relations (powers (axis q^(i+1)) (mirror p q^(j+1)) d)
      (law (q*p^n))) = box p q i j := by
  obtain ⟨hx,_,hr⟩ := independent hp hq
  apply rel_content (pow_ne_zero _ hx) hr.pow hd
  have h0 := sign_depth ho n q
  rw [←stair_plane] at h0
  exact h0.trans (grid _ _ (Nat.succ_pos _) (Nat.succ_pos _) (by omega))

end
end LocalArity
