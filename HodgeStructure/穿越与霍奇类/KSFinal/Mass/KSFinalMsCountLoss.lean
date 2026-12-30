import KSFinalMsLeakage

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem leak_reduce (u : I→ℚ) (hu : ∀ j, u j*u j=1) (p q : Fin n) (h : p≠q) (k : I)
    (m : ℕ) (x : Tensors I n) (hb : balanced m x) :
    leakagePair u k p q m x =
      ∑ t, ∑ i, if t p=i ∧ t q=i ∧ occurrences t i=m then x t^2 else 0 := by
  classical
  rw [leakagePair]
  refine Eq.trans (Finset.sum_congr rfl (fun t ht => leak_row u hu p q h k t ht m x hb)) ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans (sum_reset p q i k
    (fun t => if occurrences t i=m then x t^2 else 0)).symm ?_
  rw [fibre,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  simp [ite_and]

def pairCount (t : Index I n) (i : I) : ℚ :=
  (occurrences t i:ℚ)*((occurrences t i:ℚ)-1)

omit [Fintype I] in
theorem pair_count (t : Index I n) (i : I) (y : ℚ) :
    ∑ p, ∑ q, (if p=q then 0 else if t p=i ∧ t q=i then y else 0) =
      pairCount t i*y := by
  have he (p q : Fin n) : (if p=q then 0 else if t p=i ∧ t q=i then y else 0) =
      (if t p=i ∧ t q=i then y else 0) - (if p=q then (if t p=i then y else 0) else 0) := by
    by_cases h : p=q
    · subst q;simp
    simp [h]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hh : (∑ p, ∑ q, if t p=i ∧ t q=i then y else 0)=
      (occurrences t i:ℚ) * ((occurrences t i:ℚ)*y) := by
    simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,occurrences]
  rw [hh,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,pairCount,occurrences]
  ring

omit [Fintype I] in
theorem pair_count_if (t : Index I n) (i : I) (m : ℕ) (y : ℚ) :
    ∑ p, ∑ q, (if p=q then 0 else if t p=i ∧ t q=i ∧ occurrences t i=m then y else 0) =
      if occurrences t i=m then (m:ℚ)*((m:ℚ)-1)*y else 0 := by
  by_cases h : occurrences t i=m
  · simp only [h,and_true,ite_true]
    rw [pair_count,pairCount,h]
  simp [h]

theorem count_low (m l : ℕ) (hn : n=Fintype.card I*m+2*l)
    (t : Index I n) (h : ∀ i, occurrences t i=m ∨ occurrences t i=m+2) :
    (Finset.univ.filter fun i => occurrences t i=m).card=Fintype.card I-l := by
  have he (i) : occurrences t i+ (if occurrences t i=m then 2 else 0)=m+2 := by
    have hh := h i
    split <;> omega
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib,occ_sum,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,smul_eq_mul,Nat.mul_add] at hs
  omega

end Mass
end
end KSFinal
