import ProbeRank
import Mathlib.Algebra.Module.Submodule.Union

/-! Combine vector entries by a single separating linear functional. -/
namespace KSProbe
open Matrix
open scoped Classical
variable {K I T W : Type} [Field K] [Infinite K] [Fintype I]
    [Fintype T] [DecidableEq I] [AddCommGroup W] [Module K W]

def SameGram (A B : Matrix I T K) (u v : I → W) : Prop :=
  ∀ l : Module.Dual K W,
    Aᵀ * diagonal (l ∘ u) * A = Bᵀ * diagonal (l ∘ v) * B

omit [DecidableEq I] in
theorem separate (K : Type) [Field K] [Infinite K] [Module K W] (u v : I → W) :
    ∃ l : Module.Dual K W, ∀ i, u i ≠ v i → l (u i) ≠ l (v i) := by
  let J := {i : I // u i ≠ v i}
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
    (fun j : J => u j.val - v j.val) (fun j => sub_ne_zero.mpr j.property)
  refine ⟨l, fun i hi => ?_⟩
  have := hl ⟨i, hi⟩
  simpa only [map_sub, ne_eq, sub_eq_zero] using this

theorem missing (A R : Matrix I T K) (u v : I → W) (b : ℕ)
    (hr : Fintype.card I ≤ A.rank + b)
    (h : SameGram A (A + R) u v) :
    Fintype.card {i : I // u i ≠ v i} ≤ 2 * (R.rank + b) := by
  obtain ⟨l, hl⟩ := separate K u v
  refine le_trans ?_ (rankMissing A R (l ∘ u) (l ∘ v) b hr (h l))
  exact Fintype.card_le_of_injective
    (fun i => ⟨i.val,hl i.val i.property⟩)
    (fun _ _ eq => Subtype.ext <|
      congrArg (fun q : {i // (l ∘ u) i ≠ (l ∘ v) i} => q.val) eq)

end KSProbe
