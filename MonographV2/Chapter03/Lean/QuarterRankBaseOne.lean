import QuarterRankBaseGeometry
namespace MultiplicationBudget.BReflection.QuarterRank
open Set Matrix
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]

omit [CharZero E] in
lemma two_updates_mem (K:IntermediateField ℚ E) (b:Fin 10→E) (i j:Fin 10)
    (h:∀ k,k≠i→k≠j→b k∈K) : ∀ k,Function.update (Function.update b i 0) j 0 k∈K := by
  intro k
  by_cases hj:k=j
  · simp [hj]
  by_cases hi:k=i
  · subst k
    rw [Function.update_of_ne hj,Function.update_self]
    exact K.zero_mem
  simpa [Function.update_of_ne hj,Function.update_of_ne hi] using h k hi hj

lemma recover_b (K:IntermediateField ℚ E) (b:Fin 10→E) (ha:b 0≠0) (h:minor01 b=0)
    (known:∀ i,i≠1→b i∈K) : b 1∈K := by
  have hz:=update_mem K b 1 known
  have H:=h
  rw [minor01_affine_b] at H
  exact affine_mem K (a:=4*b 0) (b:=minor01 (Function.update b 1 0))
    (K.mul_mem (by simp) (known 0 (by decide))) (minor01_mem K _ hz)
    (mul_ne_zero (by norm_num) ha) (by simpa only [add_comm] using H)

omit [CharZero E] in
lemma recover_t (K:IntermediateField ℚ E) (b:Fin 10→E) (ht:tSlope b≠0)
    (h:minor02 b=0) (known:∀ i,i≠6→i≠1→b i∈K) : b 6∈K := by
  let z:=Function.update (Function.update b 6 0) 1 0
  have hz:=two_updates_mem K b 6 1 known
  have hs:tSlope b=tSlope z:=by rw [tSlope_indep_t,tSlope_indep_b]
  have H:=h
  rw [minor02_affine_t,minor02_indep_b (Function.update b 6 0)] at H
  exact affine_mem K (a:=tSlope b) (b:=minor02 z) (hs.symm ▸ tSlope_mem K z hz)
    (minor02_mem K z hz) ht (by simpa only [add_comm] using H)

lemma recover_k (K:IntermediateField ℚ E) (b:Fin 10→E) (hs:tSlope b=0)
    (known:∀ i,i≠3→i≠1→b i∈K) : b 3∈K := by
  let z:=Function.update (Function.update b 3 0) 1 0
  have hz:=two_updates_mem K b 3 1 known
  have H:=hs
  rw [tSlope_affine_k,tSlope_indep_b (Function.update b 3 0)] at H
  have H':(-8:E)*b 3+tSlope z=0 := by
    change tSlope z-8*b 3=0 at H
    linear_combination H
  exact affine_mem K (a:=-8) (b:=tSlope z) (by simp) (tSlope_mem K z hz) (by norm_num) H'

lemma rank1_a_nonzero (b:Fin 10→E) (ha:b 0≠0) (h1:minor01 b=0) (h2:minor02 b=0) :
    trRank (range b)≤8 := by
  by_cases ht:tSlope b=0
  · let I:Finset (Fin 10):={3,1}
    let K:=exceptField b I
    have known : ∀ i,i≠3→i≠1→b i∈K:=by intro i h3 h1;apply except_known; simp [I,h3,h1]
    have hk:=recover_k K b ht known
    have known' : ∀ i,i≠1→b i∈K := by
      intro i hi;by_cases h3:i=3
      · simpa [h3] using hk
      exact known i h3 hi
    have hb:=recover_b K b ha h1 known'
    have h:=except_rank b I (by intro i;by_cases h:i=1;simpa [h] using hb;exact known' i h)
    simpa [I] using h
  · let I:Finset (Fin 10):={6,1}
    let K:=exceptField b I
    have known : ∀ i,i≠6→i≠1→b i∈K:=by intro i h6 h1;apply except_known; simp [I,h6,h1]
    have ht':=recover_t K b ht h2 known
    have known' : ∀ i,i≠1→b i∈K := by
      intro i hi;by_cases h6:i=6
      · simpa [h6] using ht'
      exact known i h6 hi
    have hb:=recover_b K b ha h1 known'
    have h:=except_rank b I (by intro i;by_cases h:i=1;simpa [h] using hb;exact known' i h)
    simpa [I] using h

lemma rank1_a_zero (b:Fin 10→E) (ha:b 0=0) (h:minor02 b=0) : trRank (range b)≤8 := by
  have H:=h
  rw [minor02,B00_form,ha,mul_zero,zero_mul,zero_sub,neg_eq_zero] at H
  rcases mul_eq_zero.mp H with hk|ht
  · let I:Finset (Fin 10):={0,3}
    let K:=exceptField b I
    have known : ∀ i,i≠3→b i∈K := by
      intro i hi;by_cases h0:i=0
      · simp [ha,h0]
      apply except_known; simp [I,h0,hi]
    have hz:=update_mem K b 3 known
    rw [B02_affine3] at hk
    have hk':b 3∈K:=affine_mem K (a:=2) (b:=rankB (Function.update b 3 0) 0 2) (by simp)
      (rankB_base K _ hz _ _) (by norm_num) (by simpa only [add_comm] using hk)
    have h:=except_rank b I (by intro i;by_cases h:i=3;simpa [h] using hk';exact known i h)
    simpa [I] using h
  · let I:Finset (Fin 10):={0,6}
    let K:=exceptField b I
    have known : ∀ i,i≠6→b i∈K := by
      intro i hi;by_cases h0:i=0
      · simp [ha,h0]
      apply except_known; simp [I,h0,hi]
    have hz:=update_mem K b 6 known
    rw [B10_affine6] at ht
    have ht':b 6∈K:=affine_mem K (a:=4) (b:=rankB (Function.update b 6 0) 1 0) (by simp)
      (rankB_base K _ hz _ _) (by norm_num) (by simpa only [add_comm] using ht)
    have h:=except_rank b I (by intro i;by_cases h:i=6;simpa [h] using ht';exact known i h)
    simpa [I] using h

/-- Direct rational-chart proof of the codimension-two rank≤1 base bound.
It avoids the manuscript's weighted homogeneous dimension argument. -/
theorem base_rank_le1 (b:Fin 10→E) (h1:minor01 b=0) (h2:minor02 b=0) : trRank (range b)≤8 := by
  by_cases ha:b 0=0
  · exact rank1_a_zero b ha h2
  · exact rank1_a_nonzero b ha h1 h2

#print axioms base_rank_le1
end
end MultiplicationBudget.BReflection.QuarterRank
