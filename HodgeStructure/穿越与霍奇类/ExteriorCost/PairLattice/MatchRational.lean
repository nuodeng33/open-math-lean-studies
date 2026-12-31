import MatchSaturation
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Lemmas

namespace PairLattice

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
theorem denominator (s : Finset (Match ι)) (c : Match ι → ℚ) :
    ∃ m : ℕ, ∃ f : Match ι → ℤ, 0 < m ∧ ∀ q ∈ s, (m:ℚ) * c q = f q := by
  let m := ∏ q ∈ s, (c q).den
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun q _ => (c q).den_ne_zero))
  refine ⟨m,fun q => (↑(m/(c q).den):ℤ)*(c q).num,hm,?_⟩
  intro q hq
  have hd : (c q).den ∣ m := Finset.dvd_prod_of_mem _ hq
  have hv : ((c q).num:ℚ) = c q * (c q).den :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (c q).den_ne_zero)).mp (Rat.num_div_den _)
  rw [Int.cast_mul,Int.cast_natCast,hv,mul_comm (c q),←mul_assoc,←Nat.cast_mul,
      Nat.div_mul_cancel hd]

theorem rational (d : ℤ) (small : Fintype.card ι ≤ 20)
    {s : Finset (Match ι)} {c : Match ι → ℚ}
    (hz : ∀ x, ∃ z : ℤ, ∑ q ∈ s, c q * integral (polar d) gram x q = (z:ℚ)) :
    ∀ q ∈ s, ∃ t : ℤ, c q = (t:ℚ) := by
  obtain ⟨m,f,hm,hf⟩ := denominator s c
  have hsum (x) : (m:ℤ) ∣ ∑ q ∈ s, f q * integral (polar d) gram x q := by
    obtain ⟨z,hz⟩ := hz x
    refine ⟨z,?_⟩
    apply (Int.cast_injective (α := ℚ))
    rw [Int.cast_sum,Int.cast_mul,Int.cast_natCast,←hz,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q hq => by rw [Int.cast_mul,←mul_assoc,hf q hq])
  intro q hq
  obtain ⟨t,ht⟩ := exact_k3 d small hm hsum q hq
  refine ⟨t,?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm) : (m:ℚ) ≠ 0)
  rw [hf q hq,ht,Int.cast_mul,Int.cast_natCast]

end PairLattice
