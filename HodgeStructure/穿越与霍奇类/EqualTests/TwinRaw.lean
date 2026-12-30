import TwinEdge

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {p q n : ℕ}

theorem two_orders (hp : p.Prime) (hq : 0 < q) (k m : ℕ) :
    ((m:ℤ[X]) ∈ evenBox (axis q) (p:ℤ[X]) k ↔ p^(k+1) ∣ m) ∧
    ((m:ℤ[X]) ∈ bentBox (axis q) (p:ℤ[X]) k ↔ p^(2*k+1) ∣ m) := by
  obtain ⟨hx,hz,hr⟩ := independent hp hq
  have hxy : IsRelPrime (axis q) (p:ℤ[X]) := by
    intro d hd hd'
    exact hr hd (dvd_sub hd' hd)
  have hne : (1:ℤ[X]) ∉ pair (axis q) (p:ℤ[X]) := by
    rw [show pair (axis q) (p:ℤ[X]) = stair p q from sup_comm _ _]
    exact proper_stair hp hq
  constructor
  · exact scalar_order hp (second _ _) (even_absent hx (prime_int hp).ne_zero hxy hne k) m
  · apply scalar_order hp _ (bent_absent hx hz hxy hne k) m
    exact (le_trans (bent_le (axis q) (p:ℤ[X]) k) Ideal.mul_le_left)
      (Ideal.pow_mem_pow (second _ _) _)

def raw (x y : ℤ[X]) (k : ℕ) (b : Bool) := if b then y^k*(y-x) else y^(k+1)

theorem raw_rel (hp : p.Prime) (hq : 0 < q) (k : ℕ) (b : Bool) :
    IsRelPrime (axis q^(k+1)) (raw (axis q) (p:ℤ[X]) k b) := by
  have he : IsRelPrime (axis q) (p:ℤ[X]) := by
    intro d hd hd'
    exact (independent hp hq).2.2 hd (dvd_sub hd' hd)
  cases b
  · exact he.pow
  · exact he.pow.mul_right (rel_diff he).pow_left

theorem raw_small (p q k : ℕ) (b : Bool) :
    raw (axis q) (p:ℤ[X]) k b ∈ stair p q := by
  cases b
  · exact (stair p q).pow_mem_of_mem (first _ _) _ (Nat.succ_pos _)
  · exact (stair p q).mul_mem_left _ ((stair p q).sub_mem (first _ _) (second _ _))

end
end LocalArity
