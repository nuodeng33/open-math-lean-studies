module

public import StructureCompetition.CubicMenus.Balanced

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {T : Finset (Fin (n+1))} {j : ℕ}

/-- A maximizing positive edge test has both adjacent distances
exactly equal to the optimal value. -/
theorem active_gap (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hn : 0 < n) (hne : T.Nonempty) (hw : 0 < w) (he : w = menuValue b t T)
    {p q : Fin (n+1)} (hadj : Adjacent T p q) (hgap : GapTest n b t w p.val q.val) :
    ∃ (i j : ℕ) (r s : ℝ), i+j ≤ n ∧ 0 < r ∧ 0 < s ∧
      let X := schattenEquiv 𝕜 n ht (HermitianMat.diag (flat n i j r s))
      X ∈ Metric.sphere 0 1 ∧ strategyErr (normCut ht b) p X = w ∧
        strategyErr (normCut ht b) q X = w ∧ ∀ c ∈ T, w ≤ strategyErr (normCut ht b) c X := by
  obtain ⟨u,v,hu,hv,hs,hc⟩ := hgap
  have heq := hc.eq_or_lt.resolve_right fun h =>
    (menuValue_tight ht hb hn hne hw he).2
      (.inr (.inr ⟨p,q,hadj,u,v,hu,hv,hs,h⟩))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := gap_balanced 𝕜 ht hb hw p q hu hv hs heq
  exact ⟨p.val+u,n-q.val+v,level b t w u,level b t w v,by omega,
    lt_of_le_of_lt hb (level_gt hw hu),lt_of_le_of_lt hb (level_gt hw hv),
    h₁,h₂,h₃,fun c hc => h₄ c (hadj.2.2.2 c hc)⟩

/-- A worst target on the unit sphere always has at most two distinct
nonzero eigenvalues. Zero menu error only needs one nonzero value. -/
theorem worst_flat_spectrum (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hn : 0 < n) (hne : T.Nonempty) :
    ∃ (i j : ℕ) (r s : ℝ), i+j ≤ n ∧ 0 ≤ r ∧ 0 ≤ s ∧
      let X := schattenEquiv 𝕜 n ht (HermitianMat.diag (flat n i j r s))
      X ∈ Metric.sphere 0 1 ∧ menuPointErr (normCut ht b) T hne X = menuValue b t T := by
  let K := Metric.sphere (0 : Schatten 𝕜 n ht) 1
  have hK : IsCompact K := isCompact_sphere _ _
  have he := menuValue_eq ht hb hn hne hK Set.Subset.rfl Metric.sphere_subset_closedBall
  let w := menuValue b t T
  have htop (X : Schatten 𝕜 n ht) (hX : X ∈ K) : menuPointErr (normCut ht b) T hne X ≤ w :=
    (menuPointErr_le_menuErr _ hK T hne hX).trans_eq he.symm
  have ht' : 0 < t := by linarith
  have hgoal (i j : ℕ) (r s : ℝ) (h : i+j ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s)
      (hX : schattenEquiv 𝕜 n ht (HermitianMat.diag (flat n i j r s)) ∈ K)
      (herr : ∀ p ∈ T, w ≤ strategyErr (normCut ht b) p
        (schattenEquiv 𝕜 n ht (HermitianMat.diag (flat n i j r s)))) :
      menuPointErr (normCut ht b) T hne
        (schattenEquiv 𝕜 n ht (HermitianMat.diag (flat n i j r s))) = w := by
    exact le_antisymm (htop _ hX) (Finset.le_inf' hne _ herr)
  by_cases hw : 0 < w
  · obtain ⟨h,htight⟩ := menuValue_tight ht hb hn hne hw (show w = menuValue b t T by rfl)
    rcases h with ⟨p,hp,u,hu,hpu,hc⟩|⟨q,hq,v,hv,hqv,hc⟩|⟨p,q,hpq,hg⟩
    · have hsum : p.val+u+0 ≤ n := by omega
      have heq := hc.eq_or_lt.resolve_right fun h => htight (.inl ⟨p,hp,u,hu,hpu,h⟩)
      have hr := hb.trans (level_gt (b := b) (t := t) hw hu).le
      have hX := diag_on_sphere 𝕜 ht hr (le_refl 0) hsum (by
        rw [Nat.cast_zero,zero_mul,add_zero]; exact heq)
      refine ⟨_,_,_,_,hsum,hr,le_rfl,hX,hgoal _ _ _ _ hsum hr le_rfl hX ?_⟩
      intro k hk
      rw [← Real.rpow_le_rpow_iff hw.le (strategyErr_nonneg _ _ _) ht',
        strategyErr_normCut_eq_tails ht hb,HermitianMat.sortedEig_diag (flat_mono hr le_rfl)]
      exact ((high_flat_witness ht' hw hu hsum 0 b).trans
        (highTail_anti _ _ _ (Fin.mk_le_mk.mp (hp.2 hk)))).trans
        (le_add_of_nonneg_right (lowTail_nonneg _ _ _ _))
    · have hsum : 0+(n-q.val+v) ≤ n := by omega
      have heq := hc.eq_or_lt.resolve_right fun h => htight (.inr (.inl ⟨q,hq,v,hv,hqv,h⟩))
      have hs := hb.trans (level_gt (b := b) (t := t) hw hv).le
      have hX := diag_on_sphere 𝕜 ht (le_refl 0) hs hsum (by
        rw [Nat.cast_zero,zero_mul,zero_add]; exact heq)
      refine ⟨_,_,_,_,hsum,le_rfl,hs,hX,hgoal _ _ _ _ hsum le_rfl hs hX ?_⟩
      intro k hk
      rw [← Real.rpow_le_rpow_iff hw.le (strategyErr_nonneg _ _ _) ht',
        strategyErr_normCut_eq_tails ht hb,HermitianMat.sortedEig_diag (flat_mono le_rfl hs)]
      exact ((low_flat_witness ht' hw hv hsum 0 b).trans (lowTail_anti _ _ _
        (Nat.sub_le_sub_left (Fin.mk_le_mk.mp (hq.2 hk)) n))).trans
        (le_add_of_nonneg_left (highTail_nonneg _ _ _ _))
    · obtain ⟨i,j,r,s,hij,hr,hs,hX,_,_,herr⟩ := active_gap 𝕜 ht hb hn hne hw rfl hpq hg
      exact ⟨i,j,r,s,hij,hr.le,hs.le,hX,hgoal i j r s hij hr.le hs.le hX herr⟩
  · have hsum : 1+0 ≤ n := by omega
    have hX := diag_on_sphere 𝕜 ht zero_le_one (le_refl 0) hsum (by simp)
    exact ⟨1,0,1,0,hsum,zero_le_one,le_rfl,hX,
      le_antisymm (htop _ hX) ((le_of_not_gt hw).trans (menuPointErr_nonneg _ _ _ _))⟩

end StructureCompetition.CubicMenus
