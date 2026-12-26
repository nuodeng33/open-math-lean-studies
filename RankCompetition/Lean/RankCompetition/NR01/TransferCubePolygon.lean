module

public import RankCompetition.NR01.TransferCubeLinear
public import RankCompetition.NR01.TransferTransition

/-! Apply the simultaneous rank bound in the original model by
adding consecutive factor rows. A transition between the factors
may have signed coefficients when the input has smaller rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd SpanCuts

variable {n r : ℕ}

def adjacent (u : Fin n → Fin r → ℝ) (i : Fin n) := u (before i) + u i

lemma adjacent_hollow (hn : 3 ≤ n)
    {u v : Fin n → Fin r → ℝ}
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ j k, 0 ≤ v j k)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v j k) :
    Hollow (adjacent u) v := by
  have h₁ (i k) : 0 ≤ adjacent u i k := add_nonneg (hu _ _) (hu _ _)
  have hh (i j) : ∑ k, adjacent u i k * v j k = 2 * cos (theta n) * distance n i j := by
    rw [distance_slack,he,he,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => add_mul _ _ _
  refine ⟨h₁,hv,?_,?_⟩
  · intro i k
    have hz := hh i i
    rw [distance_diag,mul_zero] at hz
    exact mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
      (fun l _ => mul_nonneg (h₁ i l) (hv i l))).mp hz k (mem_univ _))
  intro i j hne
  by_contra! hc
  have hz : ∑ k, adjacent u i k * v j k = 0 := by
    apply sum_eq_zero
    intro k _
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hc k))
  rw [hh] at hz
  exact (mul_pos (mul_pos (by norm_num) (Gon.cos_pos hn)) (distance_positive i j hne)).ne' hz

theorem lower_joint (hn : 3 ≤ n)
    {u v : Fin n → Fin r → ℝ}
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ j k, 0 ≤ v j k)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v j k)
    (hs : 2 * together (adjacent u) v ≤ r+3) : prediction n ≤ r :=
  (adjacent_hollow hn hu hv he).lower hn hs

def pairedRows (p : Pair n r) := adjacent (fun i => p.U i.rev)

lemma pair_hollow (p : Pair n r) (hn : 3 ≤ n) : Hollow (pairedRows p) p.H := by
  apply adjacent_hollow hn (fun _ _ => p.u_nn _ _) p.h_nn
  intro i j
  rw [p.prod,← Gon.rev_entry,Fin.rev_rev]

theorem signed_transition (p : Pair n r) (hn : 3 ≤ n)
    (hs : 2 * finrank ℝ p.space ≤ r + 3)
    (A : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (ha : ∀ i, pairedRows p i = A (p.H i)) : prediction n ≤ r := by
  apply (pair_hollow p hn).linear hn p.H A LinearMap.id ha (fun _ => rfl)
  rwa [factor_dim]

theorem necessary_joint (p : Pair n r) (hn : 3 ≤ n) (hr : r < prediction n) :
    r+4 ≤ 2 * together (pairedRows p) p.H ∧
    r+4 ≤ 2 * together (pairedRows p.flip) p.flip.H := by
  have hl (q : Pair n r) : r+4 ≤ 2 * together (pairedRows q) q.H := by
    by_contra! h
    exact hr.not_ge ((pair_hollow q hn).lower hn (by omega))
  exact ⟨hl p,hl p.flip⟩

end RankCompetition.NR01.Transfer
