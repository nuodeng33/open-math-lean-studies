import NineCompute

namespace NineTable

theorem both (i j : V) :
    (tangentSum i j = 262144 * charges i j ∧ 65536 ≤ mass i j) ∧ checkNorm i j = true := by
  simpa only [certified, Bool.and_eq_true, decide_eq_true_eq] using allGood i j

theorem normBound (i j : V) (s t : ℕ) (hs : s < numSigns i) (ht : t < numSigns j) :
    16 ≤ normSq i j s t := by
  have h := (both i j).2
  simp only [checkNorm,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h s hs t ht

theorem masses (i j : V) : 65536 ≤ mass i j := (both i j).1.2

theorem signCount : (∑ i, numSigns i)^2 = 2500 := by
  simp [Fin.sum_univ_succ,numSigns,rows]

theorem readings (i j : V) : tangentSum i j = 262144 * charges i j := (both i j).1.1

theorem strictFromMinors (x : V → V → ℤ) (cl : Closed x)
    (different : ∃ i j, x i j ≠ x 0 0) : total tangentSum x < 0 := by
  have h := allCuts x cl different
  unfold total at *
  simp_rw [readings,mul_assoc,← Finset.mul_sum]
  exact mul_neg_of_pos_of_neg (by decide) h

theorem quadraticReal (a b : ℤ) (h : 16 ≤ a^2+b^2) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra! hh
  rw [hh.1,hh.2] at h
  norm_num at h

theorem notZero (i j : V) (s t : ℕ) (hs : s < numSigns i) (ht : t < numSigns j) :
    let z := ((terms i j).map (gauss s t)).sum
    z.1 ≠ 0 ∨ z.2 ≠ 0 :=
  quadraticReal _ _ (normBound i j s t hs ht)

set_option maxHeartbeats 2200000 in
theorem signedDiamond : ∀ e f : Edge, dst e = src f →
    ∃ u v : Edge, src u = src e ∧ dst u = src v ∧ dst v = dst f ∧
      u ≠ e ∧ step e * step f + step u * step v = 0 ∧
      ∀ a b : Edge, src a = src e → dst a = src b → dst b = dst f →
        (a = e ∧ b = f) ∨ (a = u ∧ b = v) := by decide +kernel

end NineTable
