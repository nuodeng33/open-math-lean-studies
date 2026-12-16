import ParityIsolationPrimitive
/-! # §2 exact integral height sum and divisibility before the finite isolation replay. -/
noncomputable section
set_option maxRecDepth 4096
namespace MAIS.CoinLine.ParityIsolation
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def height {U : Hidden} (P : Primitive U) (i : Site) : ℤ :=
  P.z + P.sign*P.b*p i - P.a*c i

def chargeTerm {U : Hidden} (P : Primitive U) (i : Site) : ℤ :=
  labelZ i * max (height P i) 0

def topTerm {U : Hidden} (P : Primitive U) (i : Site) : ℤ :=
  if c i = L then max (height P i) 0 else 0

theorem height_cast {U : Hidden} (P : Primitive U) (i : Site) :
    g U i = P.scale*(height P i : ℝ) := by
  conv_lhs => rw [P.rep]
  unfold g gate x height
  push_cast
  ring

theorem height_max {U : Hidden} (P : Primitive U) (i : Site) :
    max (g U i) 0 = P.scale*(max (height P i) 0 : ℤ) := by
  rw [height_cast]
  by_cases h : 0 ≤ height P i
  · have h' : (0:ℝ) ≤ (height P i : ℝ) := by exact_mod_cast h
    rw [max_eq_left h,max_eq_left (mul_nonneg P.lambda_pos.le h')]
  · have h' : (height P i : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    rw [max_eq_right (le_of_not_ge h),Int.cast_zero,mul_zero,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos P.lambda_pos.le h')]

theorem topTerm_eq {U : Hidden} (P : Primitive U) (i : Site) :
    (if c i = L then chargeTerm P i else 0) = topTerm P i := by
  unfold topTerm chargeTerm
  by_cases h : c i = L
  · have hp : p i < c i := Nat.lt_of_le_of_ne (by rw [h]; exact (encoded i).1) (encoded i).2.2.2.1
    have hpL : p i < L := by simpa only [h] using hp
    simp only [h,if_true,labelZ,if_pos hpL,one_mul]
  · simp only [h,if_false]

theorem balanced_charge {U : Hidden} (P : Primitive U) (hB : balanced U) :
    (308947:ℤ)*(∑ i : Site, chargeTerm P i) + 762055129*(∑ i : Site, topTerm P i) = 0 := by
  let k := P.scale*(eps/827^2/308947)
  have hk : 0 < k := by unfold k; exact mul_pos P.lambda_pos (by norm_num [eps])
  have hper (i : Site) :
      weight eps i * label i * max (g U i) 0 =
      k*(308947*(chargeTerm P i:ℝ)+762055129*(topTerm P i:ℝ)) := by
    rw [base_weight,height_max,←label_eq]
    by_cases hi : c i = L
    · have hp : p i < c i := Nat.lt_of_le_of_ne (by rw [hi]; exact (encoded i).1) (encoded i).2.2.2.1
      have hpL : p i < L := by simpa only [hi] using hp
      simp only [hi,if_true,topTerm,chargeTerm,labelZ,if_pos hpL,one_mul,Int.cast_one]
      unfold k
      ring
    · simp only [hi,if_false,topTerm,chargeTerm,Int.cast_mul,Int.cast_zero]
      unfold k
      ring
  unfold balanced at hB
  simp_rw [hper] at hB
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,←Int.cast_sum,←Int.cast_sum] at hB
  have hh := (mul_eq_zero.mp hB).resolve_left hk.ne'
  exact_mod_cast hh

private theorem sum_pos_site {I : Type*} [Fintype I] (f : I → ℤ) (i : I)
    (h0 : ∀ j, 0 ≤ f j) (hi : 0 < f i) : 0 < ∑ j, f j :=
  hi.trans_le (Finset.single_le_sum (f:=f) (fun j _ => h0 j) (Finset.mem_univ i))

theorem top_div_positive {U : Hidden} (P : Primitive U) (hB : balanced U)
    (htop : ∃ t : Site, c t = L ∧ 0 < g U t) :
    ∃ m : ℤ, 0 < m ∧ (∑ i : Site, topTerm P i) = 308947*m ∧
      (∑ i : Site, chargeTerm P i) = -762055129*m := by
  let T := ∑ i : Site, topTerm P i
  let C := ∑ i : Site, chargeTerm P i
  have hC : 308947*C+762055129*T = 0 := balanced_charge P hB
  obtain ⟨t,hh,ht⟩ := htop
  have hTnon (i : Site) : 0 ≤ topTerm P i := by unfold topTerm;split <;> simp
  have htpos : 0 < topTerm P t := by
    rw [height_cast P] at ht
    have hp : (0:ℝ) < (height P t : ℝ) := pos_of_mul_pos_right ht P.lambda_pos.le
    have hp' : 0 < height P t := by exact_mod_cast hp
    simp only [topTerm,hh,if_true,max_eq_left hp'.le]
    exact hp'
  have hT : 0 < T := sum_pos_site (topTerm P) t hTnon htpos
  have hdiv : (308947:ℤ) ∣ 762055129*T := by
    exact ⟨-C,by linarith only [hC]⟩
  have hcop : IsCoprime (308947:ℤ) 762055129 := by
    exact ⟨166810172,(-67627),by norm_num⟩
  obtain ⟨m,hm⟩ := hcop.dvd_of_dvd_mul_left hdiv
  refine ⟨m,?_,hm,?_⟩
  · rw [hm] at hT
    exact pos_of_mul_pos_right hT (by norm_num)
  · rw [hm] at hC
    linarith only [hC]

#print axioms top_div_positive

theorem exact_reduction_of_low_visible_end {η : ℝ} {S : State} {U : Hidden}
    (h : VisibleEnd η S U) (hE : energy (unpack S) ≤ 47/η)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0) :
    ∃ (P : Primitive U) (m : ℤ), 0 < m ∧ (∑ i : Site, topTerm P i) = 308947*m ∧
      (∑ i : Site, chargeTerm P i) = -762055129*m := by
  obtain ⟨P⟩ := primitive_of_low_visible_end h hE htie
  obtain ⟨m,hm⟩ := top_div_positive P h.2.2.1 (h.2.2.2.2.2.2.2.2 hE)
  exact ⟨P,m,hm⟩

#print axioms exact_reduction_of_low_visible_end

end MAIS.CoinLine.ParityIsolation
