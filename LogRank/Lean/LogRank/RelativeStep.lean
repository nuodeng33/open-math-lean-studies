module

public import LogRank.OppositeEntropy

/-! Relative entropy along two opposite finite perturbations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

variable {d t : ℝ}

theorem tiny_both (u : X → ℝ) (v : Y → ℝ) (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ Tiny u d t ∧ Tiny v d t := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |u i|) univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
  let M := |u i| + |v j| + 1
  have hm : 0 < M := by unfold M; positivity
  let t := d/((2+d)*M)
  have ht : 0 < t := by unfold t; positivity
  have he (a : ℝ) (ha : |a| ≤ M) : (2+d)*|t*a| ≤ d := by
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha ht.le)
      (by positivity : 0 ≤ 2+d)).trans_eq (by unfold t; field_simp)
  refine ⟨t,ht,fun x => he _ ((hi x (mem_univ _)).trans ?_),
    fun y => he _ ((hj y (mem_univ _)).trans ?_)⟩
  · unfold M; linarith only [abs_nonneg (v j)]
  unfold M; linarith only [abs_nonneg (u i)]

omit [Nonempty X] in
theorem Tiny.entropy (h : ∀ x, 0 < p x) (hd : 0 ≤ d) (e : Tiny u d t) :
    relative (perturb p u t) p + relative (perturb p u (-t)) p ≤
      t^2 * (1+d) * second p u := by
  have hs (i : X) :
      perturb p u t i * Real.log (perturb p u t i) - perturb p u t i * Real.log (p i) +
      (perturb p u (-t) i * Real.log (perturb p u (-t) i) -
        perturb p u (-t) i * Real.log (p i)) ≤
      t^2*(1+d) * (p i * u i^2) := by
    have hp := e.pos h hd i
    have hm := e.neg.pos h hd i
    unfold perturb at *
    rw [neg_mul,← sub_eq_add_neg] at hm ⊢
    rw [Real.log_mul (h i).ne' (pos_of_mul_pos_right hp (h i).le).ne',
        Real.log_mul (h i).ne' (pos_of_mul_pos_right hm (h i).le).ne']
    linarith only [mul_le_mul_of_nonneg_left (opposite_entropy hd (e i)) (h i).le]
  unfold relative div second avg
  rw [← sub_div,← sub_div,← add_div,← mul_div_assoc,← sum_sub_distrib,← sum_sub_distrib,
    ← sum_add_distrib,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hs i) (by positivity)

theorem second_shift (hp : Law p) (u : X → ℝ) :
    let m := avg (fun x => p x * u x)
    (∑ x, p x * (u x - m)) = 0 ∧ second p (fun x => u x - m) ≤ second p u := by
  let m := avg (fun x => p x * u x)
  have he : (∑ x, p x * u x) = Fintype.card X * m :=
    (mul_div_cancel₀ _ (by positivity : (Fintype.card X:ℝ) ≠ 0)).symm
  refine ⟨?_,?_⟩
  · change (∑ x, p x * (u x - m)) = 0
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.total,he,sub_self]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht x : p x * (u x - m)^2 = p x*u x^2 - 2*m*(p x*u x) + p x*m^2 := by ring
  change (∑ x, p x*(u x-m)^2) ≤ _
  simp only [ht,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hp.total,he]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)) (sq_nonneg m)]

end LogRank.Signal
