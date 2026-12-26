module

public import RankCompetition.NR01.TransferScaleUniform
public import RankCompetition.NR01.TransferScaleRational

/-! Undoing the global cosine factor costs nothing in the
real field at order 2n. At odd orders the order-n field
already contains this factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Polynomial
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower

variable {n : ℕ} {x : ℝ}

lemma field_double (n : ℕ) : generator (2*n)^2 = generator n := by
  rw [generator,generator,← Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

lemma rational_double (h : RationalAt n x) : RationalAt (2*n) x := by
  obtain ⟨y,P,Q,h₁,h₂,h₃⟩ := h
  refine ⟨y,P.comp (X^2),Q.comp (X^2),?_,?_,?_⟩
  · rw [aeval_comp,aeval_comp,map_pow,aeval_X,field_double]
    exact h₁
  · rw [pow_one,aeval_comp,aeval_comp,map_pow,aeval_X,field_double]
    rwa [pow_one] at h₂
  rw [pow_one,aeval_comp,map_pow,aeval_X,field_double]
  rwa [pow_one] at h₃

lemma rational_two (n : ℕ) : RationalAt n 2 := by simpa using rational_rat (n := n) 2

lemma factor_at_double (hn : 0 < n) : RationalAt (2*n) (2*cos (theta n)) := by
  have hh := turning (by omega : 0 < 2*n) 1 1
  have he : (2:ℝ)*1*theta (2*n) = theta n := by
    unfold theta
    push_cast
    ring
  rw [Nat.cast_one,he] at hh
  exact (rational_two _).mul ⟨_,hh⟩

lemma factor_at_odd (h : Odd n) : RationalAt n (2*cos (theta n)) := by
  have ht : Defined n 2 (cos (theta n)) := ⟨_,(entry_center h).square h.pos⟩
  exact (rational_two _).mul
    (ht.change h.pos (Nat.coprime_two_left.mpr h) (Nat.coprime_one_left _))

end RankCompetition.NR01.Transfer.Scale
