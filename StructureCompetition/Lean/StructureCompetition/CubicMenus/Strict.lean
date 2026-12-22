module

public import StructureCompetition.CubicMenus.Optimization
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {T : Finset (Fin (n+1))} {j : ℕ}

open Filter
open scoped Topology
variable {u v : ℕ}

/-- The strict tests for a fixed error tolerance. -/
def EndViolation (n : ℕ) (b t w : ℝ) (p : ℕ) : Prop :=
  ∃ u : ℕ, 1 ≤ u ∧ u ≤ n-p ∧ signCost b t w p u < 1

def GapViolation (n : ℕ) (b t w : ℝ) (p q : ℕ) : Prop :=
  ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u+v ≤ q-p ∧
    signCost b t w p u + signCost b t w (n-q) v < 1

def MenuViolation (b t w : ℝ) (T : Finset (Fin (n+1))) : Prop :=
  (∃ p, IsGreatest (T : Set (Fin (n+1))) p ∧ EndViolation n b t w p.val) ∨
  (∃ q, IsLeast (T : Set (Fin (n+1))) q ∧ EndViolation n b t w (n-q.val)) ∨
  (∃ p q, Adjacent T p q ∧ GapViolation n b t w p.val q.val)

lemma signCost_continuous (ht : 0 < t) (b : ℝ) (p u : ℕ) :
    Continuous (fun w => signCost b t w p u) := by
  unfold signCost
  have hc : Continuous (fun w : ℝ => b + w * (u:ℝ)^(-(1/t))) := by fun_prop
  exact continuous_const.mul (hc.rpow_const (fun _ => Or.inr ht.le))

lemma signCost_strict (hb : 0 ≤ b) (ht : 0 < t) (hw : 0 < w)
    {w' : ℝ} (h : w < w') (p : ℕ) (hu : 0 < u) :
    signCost b t w p u < signCost b t w' p u := by
  unfold signCost
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ?_ ?_ ht) (by positivity)
  · exact hb.trans (level_gt hw hu).le
  · exact add_lt_add_right (mul_lt_mul_of_pos_right h (by positivity)) _

lemma exists_larger_test {f : ℝ → ℝ} (hc : Continuous f) (h : f w < 1) :
    ∃ z > w, f z ≤ 1 := by
  have hh : ∀ᶠ z in 𝓝[>] w, f z < 1 :=
    (hc.continuousAt.continuousWithinAt).eventually (gt_mem_nhds h)
  have hgt : ∀ᶠ z in 𝓝[>] w, w < z := self_mem_nhdsWithin
  obtain ⟨z,hz,hz'⟩ := (hgt.and hh).exists
  exact ⟨z,hz,hz'.le⟩

theorem endViolation_iff (hb : 0 ≤ b) (ht : 0 < t) (hw : 0 < w) :
    EndViolation n b t w p ↔ ∃ z > w, EndTest n b t z p := by
  constructor
  · rintro ⟨u,hu,hs,hc⟩
    obtain ⟨z,hz,h⟩ := exists_larger_test (signCost_continuous ht b p u) hc
    exact ⟨z,hz,u,hu,hs,h⟩
  · rintro ⟨z,hz,u,hu,hs,hc⟩
    exact ⟨u,hu,hs,(signCost_strict hb ht hw hz p hu).trans_le hc⟩

theorem gapViolation_iff (hb : 0 ≤ b) (ht : 0 < t) (hw : 0 < w) :
    GapViolation n b t w p q ↔ ∃ z > w, GapTest n b t z p q := by
  constructor
  · rintro ⟨u,v,hu,hv,hs,hc⟩
    obtain ⟨z,hz,h⟩ := exists_larger_test
      ((signCost_continuous ht b p u).add (signCost_continuous ht b (n-q) v)) hc
    exact ⟨z,hz,u,v,hu,hv,hs,h⟩
  · rintro ⟨z,hz,u,v,hu,hv,hs,hc⟩
    exact ⟨u,v,hu,hv,hs,(add_lt_add (signCost_strict hb ht hw hz p hu)
      (signCost_strict hb ht hw hz (n-q) hv)).trans_le hc⟩

theorem menuViolation_iff (hb : 0 ≤ b) (ht : 0 < t) (hw : 0 < w) :
    MenuViolation b t w T ↔ ∃ z > w, MenuTest b t z T := by
  constructor
  · rintro (⟨p,hp,h⟩|⟨q,hq,h⟩|⟨p,q,hpq,h⟩)
    · obtain ⟨z,hz,h'⟩ := (endViolation_iff hb ht hw).mp h
      exact ⟨z,hz,Or.inl ⟨p,hp,h'⟩⟩
    · obtain ⟨z,hz,h'⟩ := (endViolation_iff hb ht hw).mp h
      exact ⟨z,hz,Or.inr (Or.inl ⟨q,hq,h'⟩)⟩
    · obtain ⟨z,hz,h'⟩ := (gapViolation_iff hb ht hw).mp h
      exact ⟨z,hz,Or.inr (Or.inr ⟨p,q,hpq,h'⟩)⟩
  · rintro ⟨z,hz,⟨p,hp,h⟩|⟨q,hq,h⟩|⟨p,q,hpq,h⟩⟩
    · exact Or.inl ⟨p,hp,(endViolation_iff hb ht hw).mpr ⟨z,hz,h⟩⟩
    · exact Or.inr (Or.inl ⟨q,hq,(endViolation_iff hb ht hw).mpr ⟨z,hz,h⟩⟩)
    · exact Or.inr (Or.inr ⟨p,q,hpq,(gapViolation_iff hb ht hw).mpr ⟨z,hz,h⟩⟩)

theorem menuViolation_iff_error (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    (hn : 0 < n) (hne : T.Nonempty) {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    MenuViolation b t w T ↔ w < menuErr (normCut ht b) K T hne := by
  rw [menuViolation_iff hb (by linarith) hw]
  constructor
  · rintro ⟨z,hz,h⟩
    exact hz.trans_le ((menuTest_iff_error ht hb (hw.trans hz) hn hne hK hSK hKB).mp h)
  · intro h
    exact ⟨_,h,(menuTest_iff_error ht hb (hw.trans h) hn hne hK hSK hKB).mpr le_rfl⟩

/-- Decision criterion for an error AT MOST w. Equality of mass
costs to 1 is not a strict violation. -/
theorem W_le_iff_noViolation (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    (hn : 0 < n) {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) (hj : 1 ≤ j) :
    W (normCut ht b) K j ≤ w ↔
      ∃ T : Finset (Fin (n+1)), T.Nonempty ∧ T.card ≤ j ∧ ¬MenuViolation b t w T := by
  constructor
  · intro h
    obtain ⟨T,hne,hc,he⟩ := exists_attaining_menu (normCut ht b) K hj
    exact ⟨T,hne,hc,fun hv =>
      (menuViolation_iff_error ht hb hw hn hne hK hSK hKB |>.mp hv).not_ge (he.trans_le h)⟩
  · rintro ⟨T,hne,hc,h⟩
    exact (W_le_menuErr _ hK (test_nonempty ht hn hSK) T hne hc).trans
      (le_of_not_gt (fun hv => h ((menuViolation_iff_error ht hb hw hn hne hK hSK hKB).mpr hv)))

end StructureCompetition.CubicMenus
