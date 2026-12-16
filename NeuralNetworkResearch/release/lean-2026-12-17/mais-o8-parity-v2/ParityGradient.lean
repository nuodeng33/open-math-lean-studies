import ParityPair

/-! Appendix A. A direct comparison of the *physical* probe increment.
    No convergence of the normalized gradients and no uniform margin on
    the switching gates are used. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset

def positives (u : Hidden) := (live L u).filter fun i => p i < c i
def negatives (u : Hidden) := (live L u).filter fun i => ¬ p i < c i

theorem memP {u : Hidden} {i : Site} :
    i ∈ positives u ↔ 0 < g u i ∧ p i < c i := by
  rw [positives,mem_filter,mem_live]

theorem memN {u : Hidden} {i : Site} :
    i ∈ negatives u ↔ 0 < g u i ∧ c i < p i := by
  rw [negatives,mem_filter,mem_live]
  exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne (le_of_not_gt h)
    (encoded i).2.2.2.1.symm,fun h => h.not_gt⟩

def unitFee := eps / (L : ℝ)^2 / 2
theorem fee_pos : 0 < unitFee := by norm_num [unitFee,L,eps]

def fee (S : State) (i : Site) := residual eps S i * (1 + 414 * p i)
def slope (S : State) := (∑ i ∈ positives (S 0).2, fee S i) -
                          ∑ i ∈ negatives (S 0).2, fee S i

theorem slope_update (S : State) (η : ℝ) :
    gate (update L eps η S 0).2 (probe L) =
      gate (S 0).2 (probe L) + η * (S 0).1 * slope S := by
  rw [full_gate]
  have h : (∑ i ∈ live L (S 0).2, residual eps S i * label i * ip (x i) (probe L)) =
      slope S := by
    unfold slope positives negatives
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [input.2.2.2.2]
    simp only [ip,x,fee,label,mul_zero,add_zero]
    by_cases hi : p i < c i <;> simp only [hi,not_true_eq_false,not_false_eq_true,if_true,if_false] <;> ring
  rw [h]

attribute [local irreducible] positive negative positives negatives

theorem read_nonneg {S : State} (ha : 0 < (S 0).1) (i : Site) :
    0 ≤ f S (x i) := by
  rw [f,Fin.sum_univ_one]
  exact mul_nonneg ha.le (le_max_right _ _)

theorem upper_fee {S : State} (ha : 0 < (S 0).1) {i : Site}
    (hi : i ∈ positives (S 0).2) (ht : c i < L) :
    fee S i ≤ unitFee * (1 + 414 * p i) := by
  have hp := (memP (i := i)).mp hi
  have h0 : i.1.val ≠ 0 := fun h => ht.ne ((encoded i).2.2.2.2.mp h)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold Mixed.residual unitFee
  rw [weight,if_neg h0,zero_add,label,if_pos hp.2,one_mul]
  apply div_le_div_of_nonneg_left (by have := input.2.2.1; positivity) (by norm_num)
  linarith [Real.one_le_exp (read_nonneg ha i)]

theorem lower_fee {S : State} (ha : 0 < (S 0).1) {i : Site}
    (hi : i ∈ negatives (S 0).2) :
    unitFee * (1 + 414 * p i) ≤ fee S i := by
  have hp := ((memN (i := i)).mp hi).2
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold Mixed.residual unitFee
  rw [neg_weight ((neg_iff (i := i)).mpr hp),label,if_neg hp.not_gt,neg_one_mul]
  apply div_le_div_of_nonneg_left (by have := input.2.2.1; positivity) (by positivity)
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (read_nonneg ha i))
  linarith

theorem neg_fee {S : State} (ha : 0 < (S 0).1) {i : Site}
    (hi : i ∈ negatives (S 0).2) : 414 * unitFee ≤ fee S i := by
  have hp := ((memN (i := i)).mp hi).2
  have hp' : 1 ≤ (p i : ℝ) := by exact_mod_cast ((encoded i).2.1.trans hp.le)
  apply le_trans _ (lower_fee ha hi)
  nlinarith [fee_pos]

theorem zero_card (R : Finset Site) (h : ∀ i ∈ R, p i = 0 ∧ c i < 414) :
    R.card ≤ 413 := by
  let f := fun i : Site => c i - 1
  have hs : Set.MapsTo f R (range 413) := by
    intro i hi
    have := (h i hi).2
    exact mem_range.mpr (show c i-1 < 413 by omega)
  have hj : Set.InjOn f R := by
    intro i hi j hj he
    have h0 := (h i hi).1
    have h1 := (h j hj).1
    have en := encoded i
    have ej := (encoded j).2.1
    change c i - 1 = c j - 1 at he
    exact (encoding_bijective _ _ en.1 en.2.1 en.2.2.1 en.2.2.2.1).unique
      ⟨rfl,rfl⟩ ⟨by omega,by omega⟩
  simpa only [card_range] using card_le_card_of_injOn f hs hj

theorem slope_negative {S : State} (ha : 0 < (S 0).1) (d : ℕ)
    (ht : ∀ i ∈ positives (S 0).2, c i < L)
    (hr : ∀ i ∈ positives (S 0).2, p i + d = 0 → c i < 414)
    (hp : ∀ i ∈ positives (S 0).2, 0 < p i + d →
      ∃ j ∈ negatives (S 0).2, swapped d i j)
    (hn : (negatives (S 0).2).Nonempty) :
    slope S < 0 := by
  let P := positives (S 0).2
  let N := negatives (S 0).2
  let Q := P.filter fun i => 0 < p i + d
  let R := P.filter fun i => ¬ 0 < p i + d
  have hq : ∑ i ∈ Q, fee S i ≤ ∑ j ∈ N, (fee S j - 414 * unitFee) := by
    apply swap_sum d Q N _ _ (fun j hj => sub_nonneg.mpr (neg_fee ha hj))
    intro i hi
    obtain ⟨him,hid⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hij⟩ := hp i him hid
    refine ⟨j,hj,hij,?_⟩
    have hlt := ((memP (i := i)).mp him).2
    have hji : (p i:ℝ)+1 ≤ p j := by exact_mod_cast (show p i + 1 ≤ p j by rw [hij.1]; omega)
    have hx := mul_le_mul_of_nonneg_left hji fee_pos.le
    linarith [upper_fee ha him (ht i him), lower_fee ha hj]
  have hr' (i : Site) (hi : i ∈ R) : p i = 0 ∧ c i < 414 := by
    obtain ⟨him,hid⟩ := mem_filter.mp hi
    exact ⟨by omega,hr i him (by omega)⟩
  have hR : ∑ i ∈ R, fee S i ≤ 413 * unitFee := by
    calc
      _ ≤ ∑ _i ∈ R, unitFee := by
        apply sum_le_sum
        intro i hi
        have h := (mem_filter.mp hi).1
        simpa only [(hr' i hi).1,Nat.cast_zero,mul_zero,add_zero,mul_one] using
          upper_fee ha h (ht i h)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast zero_card R hr') fee_pos.le
  have hN : (1:ℝ) ≤ N.card := by exact_mod_cast card_pos.mpr hn
  have hsum : ∑ i ∈ Q, fee S i + ∑ i ∈ R, fee S i = ∑ i ∈ P, fee S i :=
    sum_filter_add_sum_filter_not _ _ _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hq
  change (∑ i ∈ P, fee S i) - ∑ i ∈ N, fee S i < 0
  linarith [mul_le_mul_of_nonneg_right hN fee_pos.le, fee_pos]

end MAIS.CoinLine.Parity
