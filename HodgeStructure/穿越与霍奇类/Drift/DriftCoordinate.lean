import DriftVector
noncomputable section
namespace MovingPole
open PowerSeries IsLocalRing Matrix
open scoped Polynomial
attribute [local instance] jetLocal jetComplete
variable {K A : Type*} [Field K] [CommRing A] [IsLocalRing A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {i : ι} {n k d : ℕ}

theorem vectorRemainder [IsAdicComplete (maximalIdeal A) A]
    {M : Matrix ι ι A⟦X⟧} {v : ι → A⟦X⟧}
    (h : Parallel M v i) (hv : (v i).map (residue A) ≠ 0) :
    ∃ a r, ((M *ᵥ v) i).IsWeierstrassDivision (v i) a r ∧
        r^(central (v i)+1) = 0 := by
  obtain ⟨a,r,hr⟩ := exists_isWeierstrassDivision ((M *ᵥ v) i) hv
  refine ⟨a,r,hr,smallPower (d:=2) hv hr.degree_lt (by simp) ?_⟩
  have he : (M *ᵥ v) i - v i*a = (↑r : A⟦X⟧) := by rw [hr.eq_mul_add,add_sub_cancel_left]
  rw [← he,show central (v i)+1+1-2 = central (v i) by omega]
  exact shiftedColumn h a _

theorem vectorInitial
    {M : Matrix ι ι (J K n)⟦X⟧} {v : ι → (J K n)⟦X⟧}
    (h : Parallel M v i) (hv : (v i).map (residue (J K n)) ≠ 0)
    (hk : k*(central (v i)+1) ≤ n) :
    (v i).map (cut K (show k ≤ n from le_trans (Nat.le_mul_of_pos_right k (by omega)) hk)) ∣
    ((M *ᵥ v) i).map (cut K (show k ≤ n from
      le_trans (Nat.le_mul_of_pos_right k (by omega)) hk)) := by
  have kl : k ≤ n := le_trans (Nat.le_mul_of_pos_right k (by omega)) hk
  obtain ⟨a,r,hr,hn⟩ := vectorRemainder h hv
  have he : r.map (cut K kl) = 0 := by
    refine recoverPolynomial (n:=n+1) (k:=k) prime_X (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective ?_ (cut K kl) ?_ hn (by omega)
    · intro x
      rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    · intro x hx
      rw [cut,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
      exact hx
  refine ⟨a.map (cut K kl),?_⟩
  rw [hr.eq_mul_add,map_add,map_mul,← Polynomial.polynomial_map_coe,he]
  simp

end MovingPole
