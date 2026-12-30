import KSFinalDyFold

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Weight


variable {M : Type} [AddCommGroup M] [Module ℚ M] (T : Module.End ℚ M)

def total (a : ℕ) : Module.End ℚ M := aeval T (wave (2^a) (w a))

theorem total_val (a : ℕ) (x : M) :
    total T a x=∑ j∈Finset.range (2^a), w a j • ((T^j) x) :=
  eval_wave T _ _ x

theorem total_move (a k : ℕ) (x : M) : total T a ((T^k) x)=(T^k) (total T a x) := by
  rw [total_val,total_val,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,← mul_apply_eq_comp,← mul_apply_eq_comp,← pow_add,← pow_add,Nat.add_comm]

theorem total_split (a : ℕ) (x : M) :
    total T (a+1) x = ∑ j∈Finset.range (2^a),
      (w (a+1) j • ((T^j) x)+w (a+1) (2^a+j) • ((T^j) ((T^(2^a)) x))) := by
  rw [total_val,pow_succ,Nat.mul_two,Finset.sum_range_add,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_apply_eq_comp,← pow_add,Nat.add_comm j]

theorem negative (a : ℕ) (x : M) (hx : (T^(2^a)) x= -x)
    (h : total T (a+1) x=0) : x=0 := by
  apply anti T a x hx (fun j => w (a+1) j-w (a+1) (2^a+j))
    (sub_ne_zero.mpr (fold a 0).2)
  rw [total_split,hx] at h
  simpa only [map_neg,smul_neg,add_smul,neg_smul,sub_eq_add_neg] using h

theorem positive (a : ℕ) (x : M) (hx : (T^(2^a)) x=x)
    (h : total T (a+1) x=0) : total T a x=0 := by
  rw [total_split,hx] at h
  have he : (2:ℚ) • total T a x=0 := by
    rw [total_val,Finset.smul_sum]
    simpa only [← add_smul,fun j => (fold a j).1,mul_smul] using h
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem faithful (a : ℕ) (x : M) (hx : (T^(2^a)) x=x) (h : total T a x=0) : x=0 := by
  induction a with
  | zero =>
    have h0 : w 0 0=1 := by norm_num [w]
    rw [total_val] at h
    simpa [h0] using h
  | succ a ih =>
    let L := T^(2^a)
    have he : L (L x)=x := by
      rw [← mul_apply_eq_comp,← pow_two]
      rw [pow_succ, pow_mul] at hx
      exact hx
    have hs : L x=x := by
      apply sub_eq_zero.mp
      apply negative T a (L x - x)
      · change L (L x-x) = _
        rw [map_sub,he,neg_sub]
      rw [map_sub,show L=T^(2^a) from rfl,total_move,h,map_zero,sub_zero]
    exact ih hs (positive T a x hs h)

end Weight

end Dyadic
end
end KSFinal
