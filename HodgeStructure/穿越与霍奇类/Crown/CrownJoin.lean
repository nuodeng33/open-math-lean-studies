import CrestDepth
import CrownFill

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {p q j : ℕ}

theorem norm_sum (hp : p.Prime) (hj : 0 < j) :
    (∑ b ∈ range p, (X^j : ℤ[X])^b) ∈ cycl (p*j) := by
  have hn : p*j ≠ 0 := (mul_pos hp.pos hj).ne'
  have hd : p*j ∈ (p*j).divisors \ j.divisors := by
    rw [mem_sdiff,Nat.mem_divisors,Nat.mem_divisors]
    have ha : j < p*j := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hj
    exact ⟨⟨dvd_refl _,hn⟩,fun h => Nat.not_le.mpr ha (Nat.le_of_dvd hj h.1)⟩
  have he : (∑ b ∈ range p, (X^j : ℤ[X])^b) =
      ∏ i ∈ (p*j).divisors \ j.divisors, cyclotomic i ℤ := by
    apply mul_left_cancel₀ (show (X^j-1 : ℤ[X]) ≠ 0 by simpa using X_pow_sub_C_ne_zero hj (1:ℤ))
    rw [X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ (dvd_mul_left _ _) hn,
      mul_comm,geom_sum_mul,←pow_mul,mul_comm j p]
  rw [he]
  exact Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ hd)

theorem join_prime (hp : p.Prime) (hj : 0 < j) :
    (p : ℤ[X]) ∈ cycl j ⊔ cycl (p*j) := by
  let Q := Ideal.Quotient.mk (cycl j)
  have hz : (X^j-1 : ℤ[X]) ∈ cycl j :=
    Ideal.mem_span_singleton.mpr
      ((prod_cyclotomic_eq_X_pow_sub_one hj ℤ) ▸ (dvd_prod_of_mem (fun i => cyclotomic i ℤ)
        (show j ∈ j.divisors by simp [hj.ne'])))
  have h1 : Q (X^j) = 1 := by rw [← map_one Q]; exact Ideal.Quotient.eq.mpr hz
  let z := ∑ b ∈ range p, (X^j : ℤ[X])^b
  have ht : (p : ℤ[X]) - z ∈ cycl j := by
    rw [← Ideal.Quotient.eq]
    change Q _ = Q _
    simp [z,map_sum,map_pow,h1]
  exact Submodule.mem_sup.mpr ⟨_,ht,z,norm_sum hp hj,sub_add_cancel _ _⟩

theorem join_stair (hp : p.Prime) (hq : 0 < q) (hj : j ∈ signs q) :
    stair p q ≤ cycl j ⊔ cycl (p*j) := by
  apply sup_le
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (join_prime hp (positive_order hj)))
  · exact (split_law hq ▸ (le_refl (law q)) : law q ≤ layers cycl (signs q)) |>.trans
      (le_sup_of_le_left (fun _ h => in_layer.mp h _ hj))

end
end LocalArity
