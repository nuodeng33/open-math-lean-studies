module

public import LogRank.RigidPriceLayers
public import LogRank.LayersPrice

/-! Extremality at a positive degree implies maximum rank at the
first two layers. In particular, the sign matrix gains one rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Module LogRankConjecture

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {r d : ℕ} {f : X → Y → Bool}

omit [Nonempty X] [Nonempty Y] [Fintype Y] in
private theorem rank_one_degree (f : X → Y → Bool) :
    finrank ℝ (Halo.degree f 1) ≤ (Paths.signed f).rank := by
  rw [← finrank_span_range_col]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  apply Submodule.subset_span
  refine ⟨w 0,?_⟩
  ext x
  simp only [Matrix.col_apply,Fin.prod_univ_one]

theorem rigid_growth (hr : (commMatrix f).rank ≤ r) (hd : 1 ≤ d) (hdr : d < r)
    (he : finrank ℝ (Halo.degree f (d+1)) * volume r d =
      finrank ℝ (Halo.degree f d) * volume r (d+1)) :
    (Paths.signed f).rank = r+1 ∧
      1 + (Paths.signed f).rank.choose 2 ≤ finrank ℝ (Halo.degree f 2) := by
  have hs : (Paths.signed f).rank ≤ r+1 :=
    (Paths.signed_rank f).trans (Nat.succ_le_succ hr)
  obtain ⟨A,hA,ha⟩ := staircase (Nat.succ_pos r) hs
  have hm (k : ℕ) : finrank ℝ (Halo.degree f k) = mass A k := ha k
  have h₀ : 0 < mass A 0 := (degree_pos f _).trans_eq (hm 0)
  rw [hm,hm] at he
  have hk (k : ℕ) (h : k ≤ d+1) : volume r k ≤ finrank ℝ (Halo.degree f k) :=
    (rigid_mass hA h₀ hdr he h).trans_eq (hm k).symm
  have h₁ : (Paths.signed f).rank = r+1 := by
    have hlow := (hk 1 (by omega)).trans (rank_one_degree f)
    rw [show volume r 1 = r+1 by rw [volume_succ r 0,volume_zero]; simp [Nat.add_comm]] at hlow
    exact le_antisymm hs hlow
  refine ⟨h₁,?_⟩
  rw [h₁]
  apply le_of_eq_of_le _ (hk 2 (by omega))
  rw [volume_succ r 1,volume_succ r 0,volume_zero,Nat.choose_succ_succ r 1]
  change 1 + (r.choose 1 + r.choose 2) = 1 + r.choose 1 + r.choose 2
  exact (Nat.add_assoc _ _ _).symm

end LogRank.Layers
