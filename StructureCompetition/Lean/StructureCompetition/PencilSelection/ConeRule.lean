module

public import StructureCompetition.PencilSelection.AffineRules

/-!
# Lift the two functions to homogeneous rules on the punctured plane

PENCIL-SELECTION.md §3. Scale invariance includes negative
scalars. At the vertical direction both rules equal the same
analytic expression in a full conical neighborhood.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def coneLift (f g : ℝ → Selection) (v : Pair) : Selection :=
  if v.1 = 0 then g 0 else f (v.2/v.1)

def HomogeneousRule (u : Pair → Selection) := ∀ k : ℝ, k ≠ 0 → ∀ v : Pair, u (k • v) = u v

theorem coneLift_homogeneous (f g : ℝ → Selection) : HomogeneousRule (coneLift f g) := by
  intro k hk v
  simp [coneLift,Prod.smul_fst,Prod.smul_snd,mul_div_mul_left _ _ hk,hk]

variable {P : Prefix} {F G : ℝ[X]} {R : ℝ} {v : Pair} {f g : ℝ → Selection} {B : ℝ}

theorem lift_finite (hv : v.1 ≠ 0) (h : GoodNear P F G R (fun t => (1,t)) f (v.2/v.1))
    (g : ℝ → Selection) : GoodNear P F G R id (coneLift f g) v := by
  have hc : ContinuousAt (fun z : Pair => z.2/z.1) v := continuousAt_snd.div continuousAt_fst hv
  have he : coneLift f g =ᶠ[𝓝 v] fun z => f (z.2/z.1) := by
    filter_upwards [continuousAt_fst.eventually_ne hv] with z hz
    simp [coneLift,hz]
  apply GoodNear.congr _ he
  filter_upwards [hc.tendsto.eventually h,continuousAt_fst.eventually_ne hv] with z hz hn
  exact ⟨hz.1.finite hn,hz.2.comp (u := fun t : Pair => t.2/t.1)
    (contDiffAt_snd.div contDiffAt_fst hn)⟩

theorem lift_vertical (hv : v.1 = 0) (hw : v.2 ≠ 0)
    (h : GoodNear P F G R (fun s => (s,1)) g 0)
    (ht : ∀ t, B < |t| → f t = g t⁻¹) :
    GoodNear P F G R id (coneLift f g) v := by
  have hc : ContinuousAt (fun z : Pair => z.1/z.2) v := continuousAt_fst.div continuousAt_snd hw
  have hp : B*|v.1| < |v.2| := by simpa [hv] using abs_pos.mpr hw
  have he : coneLift f g =ᶠ[𝓝 v] fun z => g (z.1/z.2) := by
    filter_upwards [(continuousAt_const.mul continuousAt_fst.abs).eventually_lt
      continuousAt_snd.abs hp] with z hz
    by_cases hn : z.1 = 0
    · simp [coneLift,hn]
    have hm : B < |z.2/z.1| := by
      rw [abs_div]
      exact (lt_div_iff₀ (abs_pos.mpr hn)).mpr hz
    simp [coneLift,hn,ht _ hm,inv_div]
  apply GoodNear.congr _ he
  have hg : GoodNear P F G R (fun s => (s,1)) g (v.1/v.2) := by rwa [hv,zero_div]
  filter_upwards [hc.tendsto.eventually hg,continuousAt_snd.eventually_ne hw] with z hz hn
  exact ⟨hz.1.reciprocal hn,hz.2.comp (u := fun t : Pair => t.1/t.2)
    (contDiffAt_fst.div contDiffAt_snd hn)⟩

theorem homogeneous_rules {D : Chart} {a b : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hb : GoodRoot D P b) (hne : a ≠ b)
    (hi : GoodInfinity D P) (hr : Realizes P F G D) (R : ℝ) :
    ∃ f : Bool → Pair → Selection, (∀ i, HomogeneousRule (f i)) ∧
      ∀ v : Pair, v ≠ 0 → ∃ i, GoodNear P F G R id (f i) v := by
  obtain ⟨f,g,B,_,hf,hg,ht⟩ := affine_rules hh ha hb hne hi hr R
  refine ⟨fun i => coneLift (f i) g,fun i => coneLift_homogeneous _ _,?_⟩
  intro v hv
  by_cases h : v.1 = 0
  · have hw : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
    exact ⟨false,lift_vertical h hw hg (fun t h => ht t h false)⟩
  obtain ⟨i,hi⟩ := hf (v.2/v.1)
  exact ⟨i,lift_finite h hi g⟩

end
end StructureCompetition.PencilSelection
