import KSFinalOddWeight

namespace KSFinal
noncomputable section
namespace OddLie



variable {P : Type} [DecidableEq P]

theorem count_two (S R : Finset P) (hr : R⊆S) (x y : ℚ) :
    ∑ p∈S, (if p∈R then x else y) = (R.card:ℚ)*x + ((S.card-R.card:ℕ):ℚ)*y := by
  have he : S.filter (fun p => p∈R)=R := by
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hr]
  have hf : S.filter (fun p => ¬p∈R)=S \ R := by ext p;simp
  rw [Finset.sum_ite,he,hf,Finset.sum_const,Finset.sum_const,Finset.card_sdiff_of_subset hr,
    nsmul_eq_mul,nsmul_eq_mul]

theorem certificate (S : Finset P) (u v : ℚ) (f : Finset P → ℚ) :
    ∑ R∈S.powerset, wt S.card u v R.card *
      (∑ p∈S, (if p∈R then -u else v) * f (jump R p)) =
    ∑ R∈S.powerset, coefficient S.card u v R.card * f R := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl (fun p hp => reindex S p hp u v f (wt S.card u v))) ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R hr
  rw [← Finset.sum_mul,count_two S R (Finset.mem_powerset.mp hr)]
  rfl

theorem no_odd (S : Finset P) (hm : S.card%2=1) (u v : ℚ) (hu : u≠0)
    (f : Finset P → ℚ)
    (h : ∀ R∈S.powerset, ∑ p∈S, (if p∈R then -u else v) * f (jump R p) = 0) :
    f ∅=0 := by
  have he := certificate S u v f
  rw [Finset.sum_eq_zero (s:=S.powerset) (f:=fun R => wt S.card u v R.card *
      (∑ p∈S, (if p∈R then -u else v) * f (jump R p))) (fun R hr => by rw [h R hr,mul_zero]),
      Finset.sum_eq_single_of_mem ∅ (by simp)] at he
  · have hp : (S.card:ℚ)≠0 := by exact_mod_cast (show S.card≠0 by omega)
    have hn : coefficient S.card u v (∅:Finset P).card ≠ 0 := by
      simp [coefficient,wt,hu,hp]
    exact (mul_eq_zero.mp he.symm).resolve_left hn
  intro R hr hne
  have hr' := Finset.card_le_card (Finset.mem_powerset.mp hr)
  have hp := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
  rw [cancel _ hm _ _ hu _ hr' hp,zero_mul]

end OddLie
end
end KSFinal
