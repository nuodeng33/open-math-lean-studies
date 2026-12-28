import SlopeFinite

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

variable {B : Type*} [CommRing B] [Algebra K B] (R : Subring B) (y : B) (D : Derivation K B B)

open Polynomial

theorem chain_part (hr : ∀ x ∈ R, D x ∈ R) (p : Polynomial R) :
    D (aeval y p) - aeval y p.derivative * D y ∈ Algebra.adjoin R {y} := by
  have hx : y ∈ Algebra.adjoin R {y} := Algebra.subset_adjoin (Set.mem_singleton _)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,Polynomial.derivative_add,map_add,add_mul,add_sub_add_comm]
    exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.derivative_monomial,aeval_monomial,aeval_monomial,D.leibniz,
      D.leibniz_pow,map_mul,map_natCast,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul]
    have hD : D (algebraMap R B a) ∈ Algebra.adjoin R {y} :=
      (Algebra.adjoin R {y}).algebraMap_mem ⟨_,hr a a.property⟩
    convert mul_mem (pow_mem hx n) hD using 1
    ring

theorem acts (hr : ∀ x ∈ R, D x ∈ R) {u : B}
    (hu : u ∈ Algebra.adjoin R {y}) (hd : u * D y ∈ Algebra.adjoin R {y})
    {z : B} (hz : z ∈ Algebra.adjoin R {y}) :
    u * D z ∈ Algebra.adjoin R {y} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p,rfl⟩ := hz
  change u * D (aeval y p) ∈ Algebra.adjoin R {y}
  have h := mul_mem hu (chain_part R y D hr p)
  have h' := mul_mem (evaluated R y (derivative p)) hd
  convert add_mem h h' using 1
  ring

/-- Powers of one common denominator suffice inside the finite module. -/
theorem iterates (hr : ∀ x ∈ R, D x ∈ R) {u : B}
    (hu : u ∈ Algebra.adjoin R {y}) (hd : u * D y ∈ Algebra.adjoin R {y})
    (j : ℕ) : ∃ N : ℕ, u^N * D^[j] y ∈ Algebra.adjoin R {y} := by
  induction j with
  | zero =>
    refine ⟨0,?_⟩
    rw [pow_zero,one_mul,Function.iterate_zero_apply]
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  | succ j ih =>
    obtain ⟨n,hn⟩ := ih
    have h0 := pow_mem hu n
    have hm := mul_mem h0 (acts R y D hr hu hd hn)
    have hv := mul_mem hn (acts R y D hr hu hd h0)
    refine ⟨n+n+1,?_⟩
    rw [Function.iterate_succ_apply']
    rw [D.leibniz,smul_eq_mul,smul_eq_mul] at hm
    convert sub_mem hm hv using 1
    rw [pow_succ,pow_add]
    ring

theorem multiplier [IsDomain B] [CharZero B] (hr : ∀ x ∈ R, D x ∈ R)
    (hi : IsIntegral R y) :
    ∃ u : B, u ≠ 0 ∧ u ∈ Algebra.adjoin R {y} ∧ u * D y ∈ Algebra.adjoin R {y} := by
  obtain ⟨p,hp,hp'⟩ := separable_equation R y hi
  have ht := chain_part R y D hr p
  rw [hp,map_zero,zero_sub] at ht
  exact ⟨_,hp',evaluated R y _,neg_mem_iff.mp ht⟩

end PoleSequence
end
