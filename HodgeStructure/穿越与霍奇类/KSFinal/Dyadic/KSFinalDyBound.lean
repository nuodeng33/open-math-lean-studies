import KSFinalDyAngle

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter Weight
variable {a : ℕ} {S : Word}

theorem length_bound {j e : ℕ} (he : e≤a) (hj : j<2^e) :
    (X^j * norm a e).natDegree < 2^a := by
  have hh : 0<(2:ℕ)^a := by positivity
  have hb : (X^j * norm a e).natDegree ≤ (2^a-1:ℕ) := by
    rw [norm,Finset.mul_sum]
    apply natDegree_sum_le_of_forall_le
    intro r hr
    rw [← pow_mul,← pow_add,natDegree_X_pow]
    have ha := Finset.mem_range.mp hr
    have ht := Nat.mul_le_mul_left (2^e) ha
    rw [← pow_add,show e+(a-e)=a by omega,Nat.mul_succ] at ht
    omega
  omega

theorem one_bound (x : Letter) (h : live a x) : (chargeP a x).natDegree < 2^a := by
  cases x with
  | half => rw [chargeP,natDegree_zero];positivity
  | node b e j =>
    rw [chargeP]
    split
    · rw [natDegree_neg];exact length_bound h.1 h.2
    exact length_bound h.1 h.2

theorem total_bound (hs : ∀ x∈S, live a x) : (val a S).1.natDegree < 2^a := by
  induction S using Multiset.induction_on with
  | empty =>
    simp only [val,Multiset.map_zero,Multiset.sum_zero,Prod.fst_zero,natDegree_zero]
    positivity
  | @cons x S ih =>
    obtain ⟨hx,ht⟩ := Multiset.forall_mem_cons.mp hs
    rw [val_cons,Prod.fst_add]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (one_bound x hx) (ih ht))

theorem read_word (v : ℕ) (hs : ∀ x∈S, live a x) :
    scan a v (val a S).1 =
      (((S.card:ℤ)*2^(a+1)-residues a (5^v) S:ℤ):ℚ) := by
  induction S using Multiset.induction_on with
  | empty => simp [val,residues]
  | @cons x S ih =>
    obtain ⟨hx,ht⟩ := Multiset.forall_mem_cons.mp hs
    rw [val_cons,Prod.fst_add,map_add,show (mark a x).1=chargeP a x from rfl,
      angle v x hx,ih ht,Multiset.card_cons,Int.natCast_add]
    simp only [residues,Multiset.map_cons,Multiset.sum_cons,Int.natCast_one]
    rw [← Int.cast_add]
    congr 1
    ring

theorem zero_of_conjugates (hs : ∀ x∈S, live a x)
    (hz : ∀ v, residues a (5^v) S=(S.card:ℤ)*2^(a+1)) : (val a S).1=0 := by
  have he : modulus a∣(val a S).1 := by
    apply (scan_exact a _).mp
    intro v
    rw [read_word v hs,hz v,sub_self,Int.cast_zero]
  by_contra hn
  have hh := natDegree_le_of_dvd he hn
  rw [modulus,← C_1,natDegree_X_pow_sub_C] at hh
  exact (total_bound hs).not_ge hh

end Fermat

end Dyadic
end
end KSFinal
