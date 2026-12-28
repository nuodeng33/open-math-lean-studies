module

public import StructureCompetition.CubicMenus.BottleneckEdges
public import StructureCompetition.CubicMenus.Balanced

/-!
# Optimal witnesses for individual tests

Each positive optimum spends the entire mass budget. An endpoint needs
a single sign. A gap admits one sphere target saturating both neighbors,
even when this gap is not the largest cost in a larger menu.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t b : ℝ} {p q : Fin (n+1)}

/-- A positive endpoint optimum has a feasible excess length with mass exactly one. -/
theorem endValue_tight (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    (p : Fin (n+1)) (hw : 0 < endValue b t p) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ n - p.val ∧ signCost b t (endValue b t p) p.val u = 1 := by
  have he := endValue_isGreatest ht hb hn p
  obtain ⟨u,hu,hs,hc⟩ := (he.1.resolve_left hw.ne').2
  refine ⟨u,hu,hs,hc.eq_or_lt.resolve_right ?_⟩
  intro hlt
  obtain ⟨z,hz,hz'⟩ := (endViolation_iff hb (by linarith) hw (n := n) (p := p.val)).mp
    ⟨u,hu,hs,hlt⟩
  exact hz.not_ge (he.2 (.inr ⟨hw.trans hz,hz'⟩))

/-- A positive gap optimum admits two excess lengths with total mass exactly one. -/
theorem gapValue_tight (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (h : p < q)
    (hw : 0 < gapValue b t p q) :
    let w := gapValue b t p q
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u+v ≤ q.val-p.val ∧
      signCost b t w p.val u + signCost b t w (n-q.val) v = 1 := by
  intro w
  have he := gapValue_isGreatest ht hb hn h
  obtain ⟨u,v,hu,hv,hs,hc⟩ := (he.1.resolve_left hw.ne').2
  refine ⟨u,v,hu,hv,hs,hc.eq_or_lt.resolve_right ?_⟩
  intro hlt
  obtain ⟨z,hz,hz'⟩ := (gapViolation_iff hb (by linarith) hw (n := n)
    (p := p.val) (q := q.val)).mp ⟨u,v,hu,hv,hs,hlt⟩
  exact hz.not_ge (he.2 (.inr ⟨hw.trans hz,hz'⟩))

/-- The optimum of any individual positive gap has two simultaneous exact distances. -/
theorem gapValue_optimum (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hn : 0 < n) (h : p < q) (hw : 0 < gapValue b t p q) :
    let w := gapValue b t p q
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u+v ≤ q.val-p.val ∧
      signCost b t w p.val u + signCost b t w (n-q.val) v = 1 ∧
      let X := schattenEquiv 𝕜 n ht (HermitianMat.diag
        (flat n (p.val+u) (n-q.val+v) (level b t w u) (level b t w v)))
      X ∈ Metric.sphere 0 1 ∧ strategyErr (normCut ht b) p X = w ∧
      strategyErr (normCut ht b) q X = w ∧
      ∀ c : Fin (n+1), c ≤ p ∨ q ≤ c → w ≤ strategyErr (normCut ht b) c X := by
  obtain ⟨u,v,hu,hv,hs,hc⟩ := gapValue_tight ht hb hn h hw
  exact ⟨u,v,hu,hv,hs,hc,gap_balanced 𝕜 ht hb hw p q hu hv hs hc⟩

/-- One positive flat spectrum for the right endpoint and its negative for the left.
Each controls all counts on its side and attains equality at the endpoint. -/
theorem endValue_optimum (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hn : 0 < n) (p : Fin (n+1)) (hw : 0 < endValue b t p) :
    let w := endValue b t p
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ n - p.val ∧ signCost b t w p.val u = 1 ∧
      let r := level b t w u
      let X := schattenEquiv 𝕜 n ht (HermitianMat.diag (flat n (p.val+u) 0 r 0))
      let Z := schattenEquiv 𝕜 n ht (HermitianMat.diag (flat n 0 (p.val+u) 0 r))
      0 < r ∧ X ∈ Metric.sphere 0 1 ∧ Z ∈ Metric.sphere 0 1 ∧
      strategyErr (normCut ht b) p X = w ∧
      strategyErr (normCut ht b) (reflectCut p) Z = w ∧
      (∀ c ≤ p, w ≤ strategyErr (normCut ht b) c X) ∧
      (∀ c ≥ reflectCut p, w ≤ strategyErr (normCut ht b) c Z) := by
  intro w
  obtain ⟨u,hu,hs,hc⟩ := endValue_tight ht hb hn p hw
  refine ⟨u,hu,hs,hc,?_⟩
  intro r X Z
  have hr : 0 < r := hb.trans_lt (level_gt hw hu)
  have ht' : 0 < t := by linarith
  have hpos := Real.rpow_pos_of_pos hw t
  have hsum : p.val+u+0 ≤ n := by omega
  have hsum' : 0+(p.val+u) ≤ n := by omega
  let Y : HermitianMat 𝕜 n := HermitianMat.diag (flat n (p.val+u) 0 r 0)
  let U : HermitianMat 𝕜 n := HermitianMat.diag (flat n 0 (p.val+u) 0 r)
  have he : Y.sortedEig = flat n (p.val+u) 0 r 0 :=
    HermitianMat.sortedEig_diag (flat_mono hr.le le_rfl)
  have he' : U.sortedEig = flat n 0 (p.val+u) 0 r :=
    HermitianMat.sortedEig_diag (flat_mono le_rfl hr.le)
  have hp : highTail b t Y.sortedEig p.val = w^t := by
    rw [he]
    exact (high_flat_exact ht' hw hu hsum 0 b le_rfl hb).symm
  have hq : lowTail b t U.sortedEig (n-(reflectCut p).val) = w^t := by
    rw [he',show n-(reflectCut p).val = p.val from by simp only [reflectCut]; omega]
    exact (low_flat_exact ht' hw hu hsum' 0 b le_rfl hb).symm
  refine ⟨hr,diag_on_sphere 𝕜 ht hr.le le_rfl hsum ?_,
    diag_on_sphere 𝕜 ht le_rfl hr.le hsum' ?_,?_,?_,?_,?_⟩
  · rw [Nat.cast_zero,zero_mul,add_zero]; exact hc
  · rw [Nat.cast_zero,zero_mul,zero_add]; exact hc
  · have hz := (highTail_or_lowTail_zero ht hb p Y.sortedEig_monotone).resolve_left
      (hp.trans_ne hpos.ne')
    apply (Real.rpow_left_inj (strategyErr_nonneg _ _ _) hw.le ht'.ne').mp
    exact (strategyErr_normCut_eq_tails ht hb p Y).trans (by rw [hp,hz,add_zero])
  · have hz := (highTail_or_lowTail_zero ht hb (reflectCut p) U.sortedEig_monotone).resolve_right
      (hq.trans_ne hpos.ne')
    apply (Real.rpow_left_inj (strategyErr_nonneg _ _ _) hw.le ht'.ne').mp
    exact (strategyErr_normCut_eq_tails ht hb (reflectCut p) U).trans (by rw [hq,hz,zero_add])
  · intro c hc
    apply (Real.rpow_le_rpow_iff hw.le (strategyErr_nonneg _ _ _) ht').mp
    refine le_trans ?_ (strategyErr_normCut_eq_tails ht hb c Y).ge
    exact hp.symm.trans_le ((highTail_anti _ _ _ (Fin.mk_le_mk.mp hc)).trans
      (le_add_of_nonneg_right (lowTail_nonneg _ _ _ _)))
  · intro c hc
    apply (Real.rpow_le_rpow_iff hw.le (strategyErr_nonneg _ _ _) ht').mp
    refine le_trans ?_ (strategyErr_normCut_eq_tails ht hb c U).ge
    exact hq.symm.trans_le ((lowTail_anti _ _ _ (Nat.sub_le_sub_left (Fin.mk_le_mk.mp hc) n)).trans
      (le_add_of_nonneg_left (highTail_nonneg _ _ _ _)))

end StructureCompetition.CubicMenus
