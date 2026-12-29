import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Group.Basic
import OddMetric

noncomputable section
namespace OddCube
variable {V W : Type}

variable {d n : ℕ}

theorem uniformGap {F : Cube (d+1) → Cube n} (hc : ContinuousOn F (surface (d+1)))
    (hn : ∀ x ∈ surface (d+1), F x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ surface (d+1), ∀ y ∈ surface (d+1),
      (∀ j, |x j - y j| ≤ ε) → dist (F x) (F y) < dist (F x) 0 := by
  have hs : IsCompact (surface (d+1)) := isCompact_sphere _ _
  have hh : ContinuousOn (fun x => dist (F x) 0) (surface (d+1)) :=
    (continuous_id.dist continuous_const).comp_continuousOn hc
  obtain ⟨a,ha,ht⟩ := hs.exists_isMinOn (surface_ne d) hh
  obtain ⟨r,hr,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hc) _ (dist_pos.mpr (hn a ha))
  refine ⟨r/2,by linarith,?_⟩
  intro x hx y hy hxy
  apply lt_of_lt_of_le _ (ht hx)
  apply hm _ hx _ hy
  apply (dist_pi_lt_iff hr).mpr
  intro i
  rw [Real.dist_eq]
  linarith [hxy i]

theorem oddZero {F : Cube (n+1) → Cube n} (hc : ContinuousOn F (surface (n+1)))
    (ho : ∀ x ∈ surface (n+1), F (-x) = -F x) :
    ∃ x ∈ surface (n+1), F x = 0 := by
  cases n with
  | zero =>
    obtain ⟨x,hx⟩ := surface_ne 0
    exact ⟨x,hx,funext fun i => Fin.elim0 i⟩
  | succ m =>
    by_contra! hn
    obtain ⟨ε,he,hh⟩ := uniformGap hc hn
    apply forbidden (fun x => sig (F x)) he
    constructor
    · intro x hx
      have g := surface_iff.mpr hx
      simp only [ho _ g,rev (hn _ g)]
    · intro x y hx hy hxy
      have g := surface_iff.mpr hx
      exact closeSign (hn _ g) (hh _ g _ (surface_iff.mpr hy) hxy)

theorem antipode {x : Cube d} (hx : x ∈ surface d) : -x ∈ surface d := by
  have h : dist x 0 = 1 := hx
  change dist (-x) 0 = 1
  simpa only [dist_zero_right,norm_neg] using h

theorem borsukUlam {F : Cube (n+1) → Cube n} (hc : ContinuousOn F (surface (n+1))) :
    ∃ x ∈ surface (n+1), F x = F (-x) := by
  have hf : ContinuousOn (fun x => F x - F (-x)) (surface (n+1)) :=
    hc.sub (hc.comp continuous_neg.continuousOn (fun _ h => antipode h))
  obtain ⟨x,hx,e⟩ := oddZero hf (fun _ _ => by rw [neg_neg,neg_sub])
  exact ⟨x,hx,sub_eq_zero.mp e⟩

end OddCube
