module

public import StructureCompetition.PencilSelection.FunctionGraphs

/-!
# Semialgebraic norms in the coefficient and trial spaces

PAIR-OBSTRUCTION.md §5. The target vectors use their Euclidean
norm. A trial pair uses the maximum of the two Euclidean norms,
and a column family uses the maximum over finitely many vectors.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
  {p q : E → F} {f g : E → ℝ}

theorem SMap.sub (hp : SMap p) (hq : SMap q) : SMap (fun x => p x-q x) :=
  (smap_polynomial (PMap.fst.sub PMap.snd)).comp (hp.pair hq)

theorem SMap.zero (hf : SMap f) : Semi (fun x => f x = 0) :=
  hf.pull IsPoly.real.zero

theorem SMap.ne_zero (hf : SMap f) : Semi (fun x => f x ≠ 0) :=
  hf.zero.neg

theorem SMap.le (hf : SMap f) (hg : SMap g) : Semi (fun x => f x ≤ g x) :=
  (hf.pair hg).pull (PMap.fst.scalar.le PMap.snd.scalar)

theorem SMap.maximum (hf : SMap f) (hg : SMap g) : SMap (fun x => max (f x) (g x)) := by
  have a : IsPoly (fun z : (ℝ × ℝ) × ℝ => z.1.1) := (PMap.fst.comp PMap.fst).scalar
  have b : IsPoly (fun z : (ℝ × ℝ) × ℝ => z.1.2) := (PMap.snd.comp PMap.fst).scalar
  have c : IsPoly (fun z : (ℝ × ℝ) × ℝ => z.2) := PMap.snd.scalar
  have hm : SMap (fun z : ℝ × ℝ => max z.1 z.2) := by
    refine (((a.le b).and (b.eq c)).or ((b.le a).and (a.eq c))).congr ?_
    intro z
    dsimp only
    rcases le_total z.1.1 z.1.2 with h|h
    · rw [max_eq_right h]; constructor <;> grind
    rw [max_eq_left h]; constructor <;> grind
  exact hm.comp (hf.pair hg)

theorem ambient_square : IsPoly (fun x : Ambient => ‖x‖^2) := by
  have hs : IsPoly (fun x : Ambient => ∑ i, (x i)^2) :=
    IsPoly.sum _ (z := fun (i : Fin 65) (x : Ambient) => (x i)^2)
      (fun i _ => (IsPoly.linear (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap).pow 2)
  simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] using hs

theorem smap_ambient_norm : SMap (fun x : Ambient => ‖x‖) := by
  have ha : IsPoly (fun z : Ambient × ℝ => ‖z.1‖^2) := ambient_square.comp PMap.fst
  have hb : IsPoly (fun z : Ambient × ℝ => z.2) := PMap.snd.scalar
  refine (((IsPoly.const 0).le hb).and (ha.eq (hb.pow 2))).congr ?_
  intro z
  exact ⟨fun h => (sq_eq_sq₀ (norm_nonneg _) h.1).mp h.2,
    fun he => by rw [← he]; exact ⟨norm_nonneg _,rfl⟩⟩

theorem smap_trial_norm : SMap (fun x : TrialSpace => ‖x‖) :=
  (smap_ambient_norm.preimage PMap.fst).maximum (smap_ambient_norm.preimage PMap.snd)

theorem TrialRows.graph {x : TrialSpace} {p : TrialSpace → ℝ[X]} (h : TrialRows x p) :
    SMap (fun y => PencilSelection.coefficients (p y)) := by
  have he (i : Fin 65) : Semi (fun z : TrialSpace × Ambient => (p z.1).coeff i.val = z.2 i) :=
    (h i.val).smap.test (U := TrialSpace × Ambient) PMap.fst
      (((PMap.linear (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap).comp PMap.snd))
  refine (Semi.all_finite (p := fun (i : Fin 65) (z : TrialSpace × Ambient) =>
    (p z.1).coeff i.val = z.2 i) he).congr ?_
  intro z
  refine ⟨fun hv => ?_,fun h i => congrArg (fun v : Ambient => v i) h⟩
  ext i
  exact hv i

end
end StructureCompetition.PencilSelection
