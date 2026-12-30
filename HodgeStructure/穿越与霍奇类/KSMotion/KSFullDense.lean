import KSFullOrbit
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.FunProp

namespace KSClifford.System
open Filter Topology
noncomputable section

variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System ℝ I N)

theorem continuousDot {X : Type*} [TopologicalSpace X] {s : X} {f g : X → I → ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) :
    ContinuousAt (fun t => F.dot (f t) (g t)) s := by
  classical
  unfold dot
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
       (continuousAt_const (x := s) (y := (0:ℝ)))
  | insert i t hn ih =>
    simp only [Finset.sum_insert hn]
    exact ((continuousAt_const.mul ((continuous_apply i).continuousAt.comp hf)).mul
      ((continuous_apply i).continuousAt.comp hg)).add ih

theorem continuousFlip {X : Type*} [TopologicalSpace X] {s : X} {f g : X → I → ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (h : F.dot (f s) (f s) ≠ 0) :
    ContinuousAt (fun t => F.flipV (f t) (g t)) s := by
  have h₁ := F.continuousDot hf hg
  have h₂ := F.continuousDot hf hf
  unfold flipV
  fun_prop (disch := exact h)

theorem continuousMove {w : Fin 4 → I → ℝ} (hw : F.regular w) (x : I → ℝ) :
    ContinuousAt (fun r => F.move r x) w := by
  have h (i : Fin 4) : ContinuousAt (fun r : Fin 4 → I → ℝ => r i) w := (continuous_apply i).continuousAt
  exact F.continuousFlip (h 3) (F.continuousFlip (h 2)
     (F.continuousFlip (h 1) (F.continuousFlip (h 0) continuousAt_const (hw 0)) (hw 1))
      (hw 2)) (hw 3)

theorem nearbyRegular {w : Fin 4 → I → ℝ} (hw : F.regular w) :
    ∀ᶠ r in 𝓝 w, F.regular r := by
  unfold regular
  rw [eventually_all]
  intro i
  have hi : ContinuousAt (fun r : Fin 4 → I → ℝ => r i) w := (continuous_apply i).continuousAt
  exact (F.continuousDot hi hi).eventually_ne (hw i)

def liftDir (u : I → ℚ) : I → ℝ := fun i => (u i:ℝ)
def liftWord (w : Fin 4 → I → ℚ) : Fin 4 → I → ℝ := fun i => liftDir (w i)

omit [Fintype I] in
theorem denseWords : DenseRange (liftWord (I:=I)) := by
  have h : DenseRange (liftDir (I:=I)) :=
    DenseRange.piMap (f := fun _ : I => fun r : ℚ => (r:ℝ)) (fun _ => Rat.denseRange_cast)
  exact DenseRange.piMap (f := fun _ : Fin 4 => liftDir (I:=I)) (fun _ => h)

/-- Every neighborhood of the target contains an image under a
four-reflection word whose coordinates are rational. -/
theorem denseFrames (x y p q a : I → ℝ) (hxy : F.orthonormal x y)
    (hpq : F.orthonormal p q) (ha : F.dot a a = 1) (hp : F.dot p a = 0)
    (hq : F.dot q a = 0) (U : Set ((I → ℝ) × (I → ℝ))) (ho : U ∈ 𝓝 (p,q)) :
    ∃ w : Fin 4 → I → ℚ, F.regular (liftWord w) ∧
       (F.move (liftWord w) x, F.move (liftWord w) y) ∈ U := by
  obtain ⟨s,hs,hx,hy⟩ := F.align x y p q a hxy hpq ha hp hq
  have h := (F.continuousMove hs x).prodMk (F.continuousMove hs y)
  rw [←hx,←hy] at ho
  have b := (F.nearbyRegular hs).and (h.preimage_mem_nhds ho)
  obtain ⟨V,sub,v,sv⟩ := mem_nhds_iff.mp b
  obtain ⟨w,hw⟩ := denseWords.exists_mem_open v ⟨s,sv⟩
  exact ⟨w,sub hw⟩

end
end KSClifford.System
