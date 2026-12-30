import KSFullThetaBundle

namespace KSSeed
open KSTorus Complex
open scoped Matrix Manifold ContDiff
noncomputable section

namespace LatticeMap
variable (L : LatticeMap)

def bundleEnd (g : Pair → R2) : Prop :=
  (∀ i j, Differentiable ℂ (fun p => g p i j)) ∧
  ∀ a x, g (x+displacement a) * L.pull a x = L.pull a x * g x

def splitting (f : Pair → Column) : Prop :=
  (∀ i, Differentiable ℂ (fun p => f p i)) ∧ (∀ x, f x 1 = 1) ∧
  ∀ a x, L.pull a x *ᵥ f x = L.factor a x • f (x+displacement a)

theorem shiftBack (a : Period) (x : Pair) :
    L.matrix.symm (x+displacement (L.indices a)) = L.matrix.symm x + displacement a := by
  rw [←L.preserves,map_add,L.matrix.symm_apply_apply]

theorem simple {g : Pair → R2} (h : L.bundleEnd g) :
    ∃ c : ℂ, ∀ x, g x = c • (1:R2) := by
  let f := fun u v => g (L.matrix.symm (u,v))
  have k : DescendedEnd L.indices.range f := by
    refine ⟨?_,?_,?_⟩
    · intro v i j
      exact (h.1 i j).comp (L.matrix.symm.differentiable.comp
          (differentiable_id.prodMk (differentiable_const v)))
    · intro u i j
      exact (h.1 i j).comp (L.matrix.symm.differentiable.comp
          ((differentiable_const u).prodMk differentiable_id))
    rintro _ ⟨a,rfl⟩ x
    have t := h.2 a (L.matrix.symm x)
    rw [pull,L.matrix.apply_symm_apply] at t
    change g (L.matrix.symm (x+displacement (L.indices a))) * _ = _ * g (L.matrix.symm x)
    rwa [L.shiftBack]
  obtain ⟨n,r,p⟩ := L.cofinite
  have m := restrict k (n:=n) (fun a => p a)
  refine ⟨f 0 0 0 0,?_⟩
  intro x
  have t := m.scalar r (L.matrix x).1 (L.matrix x).2
  simpa only [f,Prod.mk.eta,L.matrix.symm_apply_apply] using t

theorem noSection {f : Pair → Column} (h : L.splitting f) : False := by
  obtain ⟨n,p,k⟩ := L.cofinite
  obtain ⟨u,hu⟩ := nonzero
  let g := fun v => f (L.matrix.symm (u,v)) 0
  have e (x : Pair) (a : Period) :
      step (n • a) x *ᵥ f (L.matrix.symm x) =
        divide (n • a) x • f (L.matrix.symm (x+displacement (n • a))) := by
    obtain ⟨b,t⟩ := k a
    rw [←t,L.shiftBack]
    have r := h.2.2 b (L.matrix.symm x)
    rwa [pull,factor,L.matrix.apply_symm_apply] at r
  apply hu
  apply noLarge _ g ((h.1 0).comp (L.matrix.symm.differentiable.comp
    ((differentiable_const u).prodMk differentiable_id))) n p
  · intro v
    have t := congrFun (e (u,v) ((0,0),(1,0))).symm 0
    simpa [g,nsmul_eq_mul,stepReal,divide,phaseZero,displacement] using t
  intro v
  have t := congrFun (e (u,v) ((0,0),(0,1))).symm 0
  simpa [g,nsmul_eq_mul,stepV,divide,phaseZero,displacement,alongV,Matrix.mulVec,dotProduct,
         Fin.sum_univ_two,h.2.1] using t

end LatticeMap
end
end KSSeed
