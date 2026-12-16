import MAISO6Tags

/-! Exact fits at arbitrary width by a small perturbation of the positive
probe basis. The archive's actual inverse is used once on the whole output
tensor. A single cubic correction then works for all t simultaneously. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6SquareProbes MAIS.O6Noncancelling Real
variable {p k : ℕ} [NeZero p]

def η : ℝ := √(1/2)
theorem η_pos : 0 < η := by unfold η; positivity
theorem η_sq : η^2 = 1/2 := Real.sq_sqrt (by norm_num)

def family (k : ℕ) (D : Output p) (t : ℝ) : Params (Slots p k) p
  | .inl (i,j) => (spike η i,spike η j,fun c => baseOutput i j c - t^3*D i j c)
  | .inr l => (spike (t * ratio (p:=p) (.inr l)) 0,spike t 0,fun _ => t)

theorem family_tagged (k : ℕ) (D : Output p) {t : ℝ} (ht : 0 < t) :
    Tagged (family k D t) (Sum.elim (fun _ => η) (fun _ => t)) := by
  rintro (⟨i,j⟩|l)
  · simp [family,rootA,rootB,ratio,η_pos]
  · exact ⟨ht,rfl,rfl⟩

open private MAIS.O6SquareProbes.oneHot from MAISO6SquareProbes

theorem base_hidden (k : ℕ) (D : Output p) (t : ℝ) (i j a b : Fin p) :
    hidden (family k D t) (.inl (i,j)) a b = probe η 1 i j a b := by
  by_cases hi : i=a <;> by_cases hj : j=b <;>
    simp [hidden,family,spike,probe,MAIS.O6SquareProbes.oneHot,hi,hj]

def excess (k : ℕ) : Output p := fun a b _ =>
  ∑ l : Fin k, hidden (family k (0 : Output p) 1) (.inr l) a b

theorem extra_equal (D : Output p) (t : ℝ) (l : Fin k) (a b c : Fin p) :
    contribution (family k D t) (.inr l) a b c =
      t^3 * hidden (family k (0 : Output p) 1) (.inr l) a b := by
  simp only [family,contribution,hidden,spike]
  split_ifs <;> ring

theorem fit_family (D : Output p) (hD : positiveReadout η D = excess k) (t : ℝ) :
    output (family k D t) = target := by
  funext a b c
  have hx : ∑ l : Fin k, contribution (family k D t) (.inr l) a b c = t^3 * excess k a b c := by
    simp only [extra_equal,excess,Finset.mul_sum]
  have hb : (∑ i, ∑ j, contribution (family k D t) (.inl (i,j)) a b c) =
      positiveReadout η baseOutput a b c - t^3 * positiveReadout η D a b c := by
    simp only [contribution,base_hidden,positiveReadout,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [family]
    ring
  rw [output,Fintype.sum_sum_type,Fintype.sum_prod_type,hx,hb,hD,base_fit η_sq,sub_add_cancel]

theorem readout_sq (i j : Fin p) : ∑ c, (baseOutput i j c)^2 ≤ 1 := by
  let y := (1:ℝ) / (p+1)
  have hs (c : Fin p) : (baseOutput i j c)^2 =
      (if i+j=c then 1-2*y else 0)+y^2 := by
    change ((if i+j=c then (1:ℝ) else 0) - 1/(Fintype.card (Fin p) + (1:ℝ)))^2 = _
    rw [Fintype.card_fin]
    change ((if i+j=c then (1:ℝ) else 0) - y)^2 = _
    split_ifs <;> ring
  simp only [hs,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold y
  field_simp
  linarith [(show 0 ≤ (p:ℝ) by positivity)]

theorem norm_start (k : ℕ) (D : Output p) : normSq (family k D 0) ≤ 2*(p:ℝ)^2 := by
  have hlt (i j : Fin p) : (∑ a,
      ((family k D 0 (.inl (i,j))).1 a ^ 2 + (family k D 0 (.inl (i,j))).2.1 a ^ 2 +
       (family k D 0 (.inl (i,j))).2.2 a ^ 2)) ≤ 2 := by
    have hsum (i : Fin p) : ∑ a, (spike η i a)^2 = 1/2 := by
      simpa [spike,ite_pow] using η_sq
    simp only [family,zero_pow (by decide : 3 ≠ 0),zero_mul,sub_zero,Finset.sum_add_distrib,hsum]
    linarith [readout_sq i j]
  unfold normSq
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hz (l : Fin k) : (∑ a,
      ((family k D 0 (.inr l)).1 a ^ 2 + (family k D 0 (.inr l)).2.1 a ^ 2 +
       (family k D 0 (.inr l)).2.2 a ^ 2)) = 0 := by simp [family,spike]
  rw [Finset.sum_eq_zero (fun l _ => hz l),add_zero]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlt i j).trans_eq ?_
  simp
  ring

#print axioms fit_family
#print axioms norm_start
end
end MAIS.O6
