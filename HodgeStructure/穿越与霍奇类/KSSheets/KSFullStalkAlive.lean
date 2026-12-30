import KSFullStalkRead

namespace KSStalk
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift sector reset grid)
open KSDeck (V Γ Sec)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U)

variable (p : V)

theorem live {F : V → A} {x : (grid A).Total} (u : T.actual F x)
    (k : ∀ z, KSDeck.plane z → F z ≠ 0) (h : (both p).Nonempty) :
    nonzero T p x := by
  obtain ⟨m,t⟩ := h
  have v : (sectionAt T x m).val p ≠ 0 := by
    rw [topAt T p x u m t]
    intro r
    exact k _ ((isJoint _ _).mp t) ((T.U _ _).injective (r.trans (map_zero _).symm))
  obtain ⟨φ,q⟩ := separator v
  refine ⟨φ,fun a => ?_⟩
  have e := ((measured p (regular p φ (sectionAt T x))).mp a).self_of_nhds
  have u₀ := e m (by simpa using t)
  apply q
  simpa [field] using u₀

def classes (k : Fin 6) (x y : (grid A).Total) :=
  ∀ p, equal T p x y ∧
    (nonzero T p x ↔ KSDeck.planeMap k p ∈ KSDeck.surface k) ∧
    (nonzero T p y ↔ KSDeck.planeMap k p ∈ KSDeck.surface k)

theorem identified (k : Fin 6) {F H : V → A} {x y : (grid A).Total}
    (u : T.actual F x) (v : T.actual H y)
    (q : KSDeck.Data.along F H) (d : ∀ z, KSDeck.plane z → F z ≠ 0) :
    classes T k x y := by
  intro z
  rw [←joint]
  refine ⟨agrees T z u v q,⟨fun c => ?_,live T z u d⟩,
    ⟨fun c => ?_,live T z v (fun r a => ?_)⟩⟩
  · exact Classical.byContradiction fun h => away T z h c
  · exact Classical.byContradiction fun h => away T z h c
  rw [←q r a]
  exact d r a

end
end KSStalk