import ParityHistLogSlice
/-! C.7: the full log-determinant bound follows from smoothness of
the derivative and nonsingularity on the compact cone section. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open Real

theorem cone_lip [Fintype ι] {P : ι → Row → Tangent} {M H : ℝ} (hH : 0 ≤ H)
    (hc : IsCompact (slab D)) (hv : Convex ℝ (slab D))
    (hs : ∀ a u, u ∈ slab D → ContDiffAt ℝ 1 (P a) u)
    (hi : ∀ a u, u ∈ slab D → ∀ A, smallSlope M A (H*D.R) →
      (base (P a u) A).det ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a u v, u ∈ slab D → v ∈ slab D → v.1 = 0 →
      ∀ t ∈ Set.Icc u.1 D.R, ∀ A, smallSlope M A (H*t) →
      |log (base (P a u) A).det - log (base (P a v) 0).det| ≤ K * (dist u v + H*t) := by
  classical
  let E := slab D ×ˢ coneSlice M (H*D.R)
  have hn := mul_nonneg hH D.hR.le
  have hg : ∀ a, ∃ k : ℝ, 0 ≤ k ∧ ∀ u ∈ E, ∀ v ∈ E,
      |charge (P a) u - charge (P a) v| ≤ k * dist u v := by
    intro a
    apply cd_lip (hc.prod (compact_slice M hn)) (hv.prod (convex_slice M _))
    intro u hu
    exact charge_cd (hs a u.1 hu.1) (hi a _ hu.1 _ hu.2)
  choose k hk hk' using hg
  have hm : 1 ≤ max M 1 := le_max_right _ _
  refine ⟨(∑ a, k a) * max M 1, mul_nonneg (sum_nonneg fun a _ => hk a)
    (zero_le_one.trans hm), ?_⟩
  intro a u v hu hv' _ t ht A hA
  have ht' := mul_nonneg hH (hu.1.1.trans ht.1)
  have hu' : (u,A) ∈ E :=
    ⟨hu,small_mono hA (mul_le_mul_of_nonneg_left ht.2 hH)⟩
  have hw : (v,(0 : Slope)) ∈ E := ⟨hv',small_zero hn⟩
  refine (hk' a _ hu' _ hw).trans ?_
  rw [mul_assoc]
  refine mul_le_mul (single_le_sum (f:=k) (fun b _ => hk b) (mem_univ a)) ?_
    dist_nonneg (sum_nonneg fun b _ => hk b)
  rw [Prod.dist_eq,dist_zero_right,mul_add]
  exact max_le ((le_mul_of_one_le_left dist_nonneg hm).trans
    (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hm) ht')))
    ((small_bound ht' hA).trans (by
      rw [mul_comm (H*t)]
      exact le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hm) dist_nonneg)))

#print axioms cone_lip

end MAIS.CoinLine.Parity.History

