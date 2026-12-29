import DriftJet

noncomputable section
namespace MovingPole
open PowerSeries IsLocalRing

attribute [local instance] jetLocal jetComplete
variable {K : Type*} [Field K] {n k d : ℕ} {p q : (J K n)⟦X⟧}

def cut (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) : J K n →+* J K k :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow X (Nat.succ_le_succ hk)))

theorem initialSegment (hg : q.map (residue (J K n)) ≠ 0) (hm : Relation d p q)
    (hk : k*(central q * (d-1) + 1) ≤ n) :
    q.map (cut K (show k ≤ n from
      le_trans (Nat.le_mul_of_pos_right k (by omega)) hk)) ∣
    p.map (cut K (show k ≤ n from
      le_trans (Nat.le_mul_of_pos_right k (by omega)) hk)) := by
  have kl : k ≤ n := le_trans (Nat.le_mul_of_pos_right k (by omega)) hk
  refine compress (n := n+1) (k := k) prime_X (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective ?_ (cut K kl) ?_ hg hm (by omega)
  · intro x
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  · intro x hx
    rw [cut,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    exact hx
end MovingPole
