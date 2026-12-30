import KSFullDeckOrbit

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter

theorem orbitExact (k : Fin 6) {x y : V} (h : plane x) (q : plane y)
    (e : planeMap k x = planeMap k y) : ∃! a : Γ, shift a x = y := by
  have z := congrArg (KSPatch.split k) e
  rw [descends,descends] at z
  obtain ⟨r,hr⟩ := Atlas.equivalent (B:=Four) (z.symm)
  refine ⟨(r 2,r 3),?_,?_⟩
  · have f : displacement (r 2) = (y 4,y 5)-(x 4,x 5) := congrFun hr 2
    have g : displacement (r 3) = (y 6,y 7)-(x 6,x 7) := congrFun hr 3
    obtain ⟨u₀,u₁,u₂,u₃⟩ := h
    obtain ⟨v₀,v₁,v₂,v₃⟩ := q
    funext i
    fin_cases i <;> simp [shift,offset,f,g,u₀,u₁,u₂,u₃,v₀,v₁,v₂,v₃]
  intro a u
  have d : offset a = y-x := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact u
  apply Prod.ext
  · apply displacementInjective
    have r₂ : displacement (r 2) = (y 4,y 5)-(x 4,x 5) := congrFun hr 2
    exact (Prod.ext (congrFun d 4) (congrFun d 5)).trans r₂.symm
  apply displacementInjective
  have r₃ : displacement (r 3) = (y 6,y 7)-(x 6,x 7) := congrFun hr 3
  exact (Prod.ext (congrFun d 6) (congrFun d 7)).trans r₃.symm

theorem cover (k : Fin 6) : planeMap k '' {x | plane x} = surface k := by
  ext y
  constructor
  · rintro ⟨x,h,rfl⟩
    exact liftable _ h
  intro h
  exact ⟨_,(represents k y h).1,(represents k y h).2⟩

theorem torsor (k : Fin 6) (x : V) (h : plane x) (y : V) (p : plane y) :
    planeMap k x = planeMap k y ↔ ∃! a, shift a x = y :=
  ⟨orbitExact _ h p,fun ⟨a,t,_⟩ => t ▸ (orbit k a x).symm⟩

end
end KSDeck