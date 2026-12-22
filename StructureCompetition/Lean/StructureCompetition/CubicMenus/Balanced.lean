module

public import StructureCompetition.CubicMenus.Strict

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {T : Finset (Fin (n+1))} {j : ℕ}

variable {i u v : ℕ}

lemma high_flat_exact (ht : 0 < t) (hw : 0 < w) (hu : 0 < u)
    (h : p+u+j ≤ n) (z b : ℝ) (hz : 0 ≤ z) (hb : 0 ≤ b) :
    w^t = highTail b t (flat n (p+u) j (level b t w u) z) p := by
  let S := Finset.univ.filter fun k : Fin n => n-(p+u) ≤ k.val ∧ k.val < n-p
  have hcard : S.card = u := by
    rw [card_slots (Nat.sub_le _ _) (by omega)]
    omega
  have hflat (k) (hk : k ∈ S) : flat n (p+u) j (level b t w u) z k = level b t w u := by
    have hk' := (Finset.mem_filter.mp hk).2
    rw [flat,ite_eq_right (by omega),ite_eq_left hk'.1]
  let f := fun k => max (flat n (p+u) j (level b t w u) z k - b) 0 ^ t
  calc
    _ = ∑ k ∈ S, f k := by
      rw [Finset.sum_congr (s₂ := S) (g := fun _ => max (level b t w u-b) 0 ^ t) rfl
        (fun k hk => by simp only [f,hflat k hk]),Finset.sum_const,hcard,nsmul_eq_mul,
        tail_at_level ht hw hu]
    _ = _ := by
      apply Finset.sum_subset
      · exact fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.2⟩
      intro k hk hk'
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hk hk'
      have he : k.val < n-(p+u) := by omega
      unfold f flat
      rw [max_eq_right _ ,Real.zero_rpow ht.ne']
      split_ifs <;> first | omega | linarith

lemma low_flat_exact (ht : 0 < t) (hw : 0 < w) (hv : 0 < v)
    (h : i+(q+v) ≤ n) (z b : ℝ) (hz : 0 ≤ z) (hb : 0 ≤ b) :
    w^t = lowTail b t (flat n i (q+v) z (level b t w v)) q := by
  let S := Finset.univ.filter fun k : Fin n => q ≤ k.val ∧ k.val < q+v
  have hcard : S.card = v := by
    rw [card_slots (by omega) (by omega)]
    omega
  have hflat (k) (hk : k ∈ S) : -flat n i (q+v) z (level b t w v) k = level b t w v := by
    rw [flat,ite_eq_left (Finset.mem_filter.mp hk).2.2,neg_neg]
  let f := fun k => max (-flat n i (q+v) z (level b t w v) k - b) 0 ^ t
  calc
    _ = ∑ k ∈ S, f k := by
      rw [Finset.sum_congr (s₂ := S) (g := fun _ => max (level b t w v-b) 0 ^ t) rfl
        (fun k hk => by simp only [f,hflat k hk]),Finset.sum_const,hcard,nsmul_eq_mul,
        tail_at_level ht hw hv]
    _ = _ := by
      apply Finset.sum_subset
      · exact fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.1⟩
      intro k hk hk'
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hk hk'
      have he : q+v ≤ k.val := by omega
      unfold f flat
      rw [max_eq_right _ ,Real.zero_rpow ht.ne']
      split_ifs <;> first | omega | linarith


/-- At the optimum a successful test is tight, with no leftover mass. -/
lemma menuValue_tight (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (hne : T.Nonempty)
    (hw : 0 < w) (he : w = menuValue b t T) :
    MenuTest b t w T ∧ ¬MenuViolation b t w T := by
  let K := Metric.sphere (0 : Schatten ℝ n ht) 1
  have hK : IsCompact K := isCompact_sphere _ _
  have hh := he.trans (menuValue_eq ht hb hn hne hK Set.Subset.rfl Metric.sphere_subset_closedBall)
  rw [menuTest_iff_error ht hb hw hn hne hK Set.Subset.rfl Metric.sphere_subset_closedBall,
    menuViolation_iff_error ht hb hw hn hne hK Set.Subset.rfl Metric.sphere_subset_closedBall]
  exact ⟨hh.le,hh.ge.not_gt⟩

lemma diag_on_sphere (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : i+j ≤ n) (hc : (i:ℝ)*r^t+(j:ℝ)*s^t = 1) :
    schattenEquiv 𝕜 n ht (HermitianMat.diag (flat n i j r s)) ∈ Metric.sphere 0 1 := by
  rw [sphere_mem_iff, MatrixPolynomial.schattenNorm,HermitianMat.sortedEig_diag (flat_mono hr hs),
    flat_mass h hr hs (by linarith),hc,Real.one_rpow]

/-- An interior edge can be active on both sides simultaneously. -/
theorem gap_balanced (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    (p q : Fin (n+1)) (hu : 0 < u) (hv : 0 < v) (hs : u+v ≤ q.val-p.val)
    (hc : signCost b t w p.val u + signCost b t w (n-q.val) v = 1) :
    let Y := HermitianMat.diag (𝕜 := 𝕜)
      (flat n (p.val+u) (n-q.val+v) (level b t w u) (level b t w v))
    let X := schattenEquiv 𝕜 n ht Y
    X ∈ Metric.sphere 0 1 ∧ strategyErr (normCut ht b) p X = w ∧
      strategyErr (normCut ht b) q X = w ∧
      ∀ c : Fin (n+1), c ≤ p ∨ q ≤ c → w ≤ strategyErr (normCut ht b) c X := by
  intro Y X
  have h₁ : 0 ≤ level b t w u := hb.trans (level_gt hw hu).le
  have h₂ : 0 ≤ level b t w v := hb.trans (level_gt hw hv).le
  have ht' : 0 < t := by linarith
  have hsum : (p.val+u)+(n-q.val+v) ≤ n := by omega
  have he : Y.sortedEig = flat n (p.val+u) (n-q.val+v) (level b t w u) (level b t w v) :=
    HermitianMat.sortedEig_diag (flat_mono h₁ h₂)
  have hp : highTail b t Y.sortedEig p.val = w^t := by
    rw [he]
    exact (high_flat_exact ht' hw hu hsum _ _ h₂ hb).symm
  have hq : lowTail b t Y.sortedEig (n-q.val) = w^t := by
    rw [he]
    exact (low_flat_exact ht' hw hv hsum _ _ h₁ hb).symm
  have hh (c : Fin (n+1)) : strategyErr (normCut ht b) c X ^ t =
      highTail b t Y.sortedEig c.val + lowTail b t Y.sortedEig (n-c.val) :=
    strategyErr_normCut_eq_tails ht hb c Y
  have hw' := Real.rpow_pos_of_pos hw t
  refine ⟨diag_on_sphere 𝕜 ht h₁ h₂ hsum hc,?_,?_,?_⟩
  · have hz := (highTail_or_lowTail_zero ht hb p Y.sortedEig_monotone).resolve_left
      (hp.trans_ne hw'.ne')
    apply (Real.rpow_left_inj (strategyErr_nonneg _ _ _) hw.le ht'.ne').mp
    rw [hh,hp,hz,add_zero]
  · have hz := (highTail_or_lowTail_zero ht hb q Y.sortedEig_monotone).resolve_right
      (hq.trans_ne hw'.ne')
    apply (Real.rpow_left_inj (strategyErr_nonneg _ _ _) hw.le ht'.ne').mp
    rw [hh,hq,hz,zero_add]
  · intro c h
    rw [← Real.rpow_le_rpow_iff hw.le (strategyErr_nonneg _ _ _) ht',hh]
    rcases h with h|h
    · exact hp.symm.trans_le ((highTail_anti _ _ _ (Fin.mk_le_mk.mp h)).trans
        (le_add_of_nonneg_right (lowTail_nonneg _ _ _ _)))
    · exact hq.symm.trans_le ((lowTail_anti _ _ _ (Nat.sub_le_sub_left (Fin.mk_le_mk.mp h) n)).trans
        (le_add_of_nonneg_left (highTail_nonneg _ _ _ _)))

end StructureCompetition.CubicMenus
