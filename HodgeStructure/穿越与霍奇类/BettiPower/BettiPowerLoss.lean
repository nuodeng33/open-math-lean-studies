import BettiPowerEnvelope

noncomputable section
namespace BettiPower
open Real

variable {I J : Type*} [Fintype I] [Fintype J] (F : J → I → ℝ)


theorem block {q : I → ℤ} {p : J → ℤ} {C η : ℝ}
    (h : exp (-C - (1 + η) * ∑ i, clipped (q i)) ≤ ∏ j, |gap F q p j|) :
    (∀ j, gap F q p j ≠ 0) ∧
      -C - (1 + η) * ∑ i, clipped (q i) ≤ ∑ j, log |gap F q p j| := by
  have hp : 0 < ∏ j, |gap F q p j| := (exp_pos _).trans_le h
  have hn : ∀ j, gap F q p j ≠ 0 := by
    intro j hj
    have hz : (∏ k, |gap F q p k|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj,abs_zero])
    exact hp.ne' hz
  have w := log_le_log (exp_pos _) h
  rw [log_exp,log_prod (fun j _ => abs_ne_zero.mpr (hn j))] at w
  exact ⟨hn,w⟩

theorem upper_sum (b : I → ℝ) (a : ℝ) (h : ∀ i, b i ≤ a) :
    (∑ i, b i) ≤ dim I * a := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dim] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

theorem one_deficit (b : I → ℝ) (a : ℝ) (h : ∀ i, b i ≤ a) (k : I) :
    a - b k ≤ dim I * a - ∑ i, b i := by
  have hle := Finset.single_le_sum (f:=fun i => a-b i)
    (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ k)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    dim] using hle

/-- A single inequality accounts for *both* deficits. A small
coordinate on either side consumes the available logarithmic slack. -/
theorem losses {q : I → ℤ} {p : J → ℤ} {t C η a : ℝ}
    (h : exp (-C - (1 + η) * ∑ i, clipped (q i)) ≤ ∏ j, |gap F q p j|)
    (hb : Budget q t (dim J)) (ht : 0 ≤ t) (he : 0 ≤ η)
    (ha : ∀ j, |gap F q p j| ≤ exp (a - dim I*t)) :
    ∀ i j, (dim J*t - clipped (q i)) + (a-dim I*t - log |gap F q p j|) ≤
      C + dim J*a + η * (dim I * dim J) * t := by
  obtain ⟨hne,hlo⟩ := block F h
  have hi := cap_bound hb ht (Nat.cast_nonneg _)
  have hj : ∀ j, log |gap F q p j| ≤ a - dim I*t := by
    intro j
    simpa using log_le_log (abs_pos.mpr (hne j)) (ha j)
  intro i j
  have yi := one_deficit _ _ hi i
  have yj := one_deficit _ _ hj j
  have he' := mul_le_mul_of_nonneg_left (upper_sum _ _ hi) he
  linarith only [yi,yj,he',hlo]

end BettiPower
