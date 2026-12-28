module

public import StructureCompetition.PencilSelection.SelectionWeights

/-!
# Open domains with a single bound on the chosen data

Bound the five scalar interpolation parameters and every
ordinary coefficient of eight polynomials. The possibility of
truncating the check at row twelve is a consequence of the marks.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def WithinBound (F G : ℝ[X]) (B : ℝ) (s : Selection) : Prop :=
  (∀ i, |s.weights i| < B) ∧ (∀ i n, |(s.data F G i).coeff n| < B)

def ruleDomain (P : Prefix) (F G : ℝ[X]) (R B : ℝ) (f : Pair → Selection) : Set Pair :=
  {v | v ≠ 0 ∧ ∀ᶠ z in 𝓝 v,
    SelectsAt P F G R z (f z) ∧ AnalyticSelection f z ∧ WithinBound F G B (f z)}

variable {P : Prefix} {F G : ℝ[X]} {R B C : ℝ} {v : Pair} {f : Pair → Selection}

theorem ruleDomain_open (P : Prefix) (F G : ℝ[X]) (R B : ℝ) (f : Pair → Selection) :
    IsOpen (ruleDomain P F G R B f) := isOpen_ne.inter isOpen_setOfPred_eventually_nhds

theorem ruleDomain_mono (h : B ≤ C) : ruleDomain P F G R B f ⊆ ruleDomain P F G R C f := by
  rintro x ⟨hx,he⟩
  refine ⟨hx,?_⟩
  filter_upwards [he] with z hz
  exact ⟨hz.1,hz.2.1,fun i => (hz.2.2.1 i).trans_le h,
    fun i n => (hz.2.2.2 i n).trans_le h⟩

theorem local_bound (hv : v ≠ 0) (h : GoodNear P F G R id f v) :
    ∃ B : ℝ, 0 < B ∧ v ∈ ruleDomain P F G R B f := by
  obtain ⟨hs,ha⟩ := (show ∀ᶠ z in 𝓝 v, _ from h).self_of_nhds
  have hw : ∀ᶠ B : ℝ in atTop, ∀ i, |(f v).weights i| < B :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  have hd : ∀ᶠ B : ℝ in atTop, ∀ i, ∀ n : Fin 13, |((f v).data F G i).coeff n| < B :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨B,hB,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℝ)).and (hw.and hd)).exists
  have hp : ∀ᶠ z in 𝓝 v, ∀ i, |(f z).weights i| < B :=
    eventually_all.mpr fun i => (ha.weights hs.distinct i).continuousAt.abs.eventually_lt
      continuousAt_const (h₁ i)
  have hq : ∀ᶠ z in 𝓝 v, ∀ i, ∀ n : Fin 13, |((f z).data F G i).coeff n| < B :=
    eventually_all.mpr fun i => eventually_all.mpr fun n =>
      (ha.data F G i n).continuousAt.abs.eventually_lt continuousAt_const (h₂ i n)
  refine ⟨B,hB,hv,?_⟩
  filter_upwards [h,hp,hq] with z hz hx hy
  refine ⟨hz.1,hz.2,hx,fun i n => ?_⟩
  by_cases hn : n < 13
  · exact hy i ⟨n,hn⟩
  rw [coeff_eq_zero_of_natDegree_lt ((hz.1.data_degree i).trans_lt (by omega)),abs_zero]
  exact hB

theorem HomogeneousRule.saturated (h : HomogeneousRule f) (hv : v ∈ ruleDomain P F G R B f)
    {k : ℝ} (hk : k ≠ 0) : k • v ∈ ruleDomain P F G R B f := by
  let u : Pair → Pair := fun z => k⁻¹ • z
  have hu (z : Pair) : ContDiffAt ℝ ω u z := by unfold u; fun_prop
  have he : f ∘ u = f := funext (h _ (inv_ne_zero hk))
  have ht : Tendsto u (𝓝 (k • v)) (𝓝 v) := by
    simpa only [u,inv_smul_smul₀ hk] using (hu (k • v)).continuousAt.tendsto
  refine ⟨smul_ne_zero hk hv.1,?_⟩
  filter_upwards [ht.eventually hv.2] with z hz
  have hs := hz.1.scale k
  have ha := hz.2.1.comp (hu z)
  have hb := hz.2.2
  rw [he] at ha
  rw [show k • u z = z from smul_inv_smul₀ hk z,show f (u z) = f z from congrFun he z] at hs
  rw [show f (u z) = f z from congrFun he z] at hb
  exact ⟨hs,ha,hb⟩

end
end StructureCompetition.PencilSelection
