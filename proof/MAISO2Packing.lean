module

public import MAISO2Information
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! A finite packing converse via second moments instead of Fano.
It is stated for the actual risk infimum even if it is not attained. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


omit [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype G] in
theorem pair_triangle (i : G) (x y : Table (K i)) (a : Report K) :
    dist x y ≤ cost i x a + cost i y a := by
  unfold cost
  split
  · rw [dist_comm (a.2 i) x]
    exact dist_triangle _ _ _
  · linarith [table_dist x y]

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype G] in
theorem separated_probe (i : G) (X : I → Table (K i)) {r : ℝ}
    (h : ∀ j k, j ≠ k → 2*r ≤ dist (X j) (X k)) (a : Report K)
    (v : I → ℝ) (hv : ∀ j, 0 ≤ v j) :
    probeSum r (-1) v (fun j => cost i (X j) a) ≤ r^2 := by
  have hn (j : I) (hj : r ≤ cost i (X j) a) :
      probe r (-1) (v j) (cost i (X j) a) ≤ 0 := by
    unfold probe
    linarith [mul_nonpos_of_nonneg_of_nonpos (hv j) (sub_nonpos.mpr hj),sq_nonneg (v j)]
  unfold probeSum
  by_cases hm : ∃ j, cost i (X j) a < r
  · obtain ⟨j,hj⟩ := hm
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hb : probe r (-1) (v j) (cost i (X j) a) ≤ r^2 := by
      unfold probe
      linarith [mul_nonneg (hv j) (cost_bounds i (X j) a).1,sq_nonneg (v j-r)]
    apply (add_le_add hb (Finset.sum_nonpos ?_)).trans (add_zero _).le
    intro k hk
    apply hn
    linarith [pair_triangle i (X k) (X j) a,h k j (Finset.mem_erase.mp hk).1]
  · push_neg at hm
    exact (Finset.sum_nonpos (fun j _ => hn j (hm j))).trans (sq_nonneg _)

theorem log_information {z : ℝ} (hz : 0 < z) (h : z ≤ sqFactor ζ ^ n) :
    Real.log z ≤ n * (1-2*ζ)^2 := by
  have he := Real.log_le_log hz h
  rw [Real.log_pow] at he
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (sqFactor_ge ζ))
  exact he.trans (mul_le_mul_of_nonneg_left (by simpa [sqFactor] using hl) (Nat.cast_nonneg _))

variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε : ℝ}

omit [Fintype H] in
theorem packing_converse (hd : 0 ≤ δ) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (he : 0 < ε)
    (i : G) (X : I → Table (K i)) [Nonempty I] (hx : ∀ j, X j ∈ N i)
    (h : ∀ j k, j ≠ k → 4*ε ≤ dist (X j) (X k))
    (hr : R (experiment N A δ) ζ n ≤ ε) :
    Real.log ((Fintype.card I:ℝ)/4) ≤ n * (1-2*ζ)^2 := by
  have hs := risk_probe A hd hz n i X hx (2*ε) (-1) ((2*ε)^2) ε (by norm_num)
    (sq_nonneg _) he.le (separated_probe i X (fun j k hjk => by linarith [h j k hjk]))
  have hi : (0:ℝ)< Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply log_information (by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
  unfold probe at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hr (mul_nonneg hi.le he.le)]

#print axioms packing_converse

end
end MAIS.O2.Radius
