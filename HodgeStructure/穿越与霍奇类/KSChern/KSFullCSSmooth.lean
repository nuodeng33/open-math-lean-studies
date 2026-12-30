import KSFullCSAlt

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

abbrev Coordinates3 := (Fin 3 → C) → ℝ
def record : Flat C 3 →ₗ[ℝ] Coordinates3 where
  toFun F m := F (fun i => e (m i))
  map_add' := by intro f g; funext m; rfl
  map_smul' := by intro c f; funext m; rfl

theorem recordInj : Function.Injective record := by
  intro F G h
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (Pi.basisFun ℝ C).ext_alternating
  intro m _
  have k (i : C) : Pi.basisFun ℝ C i = e i := by rw [Pi.basisFun_apply,e]
  simp only [k]
  exact congrFun h m

theorem byValues {w : V → Flat C 3} (h : ∀ v, ContDiff ℝ ∞ (fun x => w x v)) :
    ContDiff ℝ ∞ w := by
  obtain ⟨g,hg⟩ := record.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr recordInj)
  let L := LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=Coordinates3) (F':=Flat C 3) g
  have q : w = L ∘ (record ∘ w) := by
    funext x
    exact (LinearMap.congr_fun hg (w x)).symm
  have v : ContDiff ℝ ∞ (record ∘ w) := contDiff_pi.mpr (fun _ => h _)
  exact q.symm ▸ L.contDiff.comp v

variable {A K : Forms N}

theorem smooth.triForm (s : smooth A) (k : smooth K) :
    ContDiff ℝ ∞ (KSChern.triForm K s) :=
  byValues (fun v => k.triangleEval s (v 0) (v 1) (v 2))

theorem derivative (s : smooth A) (k : smooth K) (x : V) (v : Fin 4 → V) :
    extDeriv (triForm K s) x v = edge K A x (v 0) (v 1) (v 2) (v 3) := by
  rw [extDeriv_apply ((s.triForm k).differentiable (by simp) x),Fin.sum_univ_four]
  change (-1:ℤ)^0 • dd (v 0) (triangle K A (v 1) (v 2) (v 3)) x +
    (-1:ℤ)^1 • dd (v 1) (triangle K A (v 0) (v 2) (v 3)) x +
    (-1:ℤ)^2 • dd (v 2) (triangle K A (v 0) (v 1) (v 3)) x +
    (-1:ℤ)^3 • dd (v 3) (triangle K A (v 0) (v 1) (v 2)) x = _
  norm_num [edge,sub_eq_add_neg]


end
end KSChern
