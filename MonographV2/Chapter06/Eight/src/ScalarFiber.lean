import ZeroSlackFlags
namespace MF25.ChapterSix.ScalarFiber
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory
open scoped Polynomial
noncomputable section
set_option maxRecDepth 8192
def paste {n : ℕ} (x : Fin n→ℝ) (t : ℝ) : Fin (n+1)→ℝ := Fin.lastCases t x
private def plug {n : ℕ} : ((Fin n→ℝ)×ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ) where
  toFun v := paste v.1 v.2
  map_add' x y := by ext i;refine Fin.lastCases ?_ (fun i=>?_) i <;> simp [paste]
  map_smul' r y := by ext i;refine Fin.lastCases ?_ (fun i=>?_) i <;> simp [paste]
theorem generic_scalar {n : ℕ} {S : Set (VectorAt (n+1))} (h:Thin S) :
    ∃ g : VectorAt n→ℝ, IsPoly g ∧ (∀ᵐ x ∂volume, g x ≠0) ∧
      ∀ x, g x≠0 → Set.Finite {t:ℝ|paste x t ∈ S} := by
  obtain ⟨f,hf,ha,hz⟩ := h
  obtain ⟨w,hw⟩ := ha.exists
  let tw := w (Fin.last (n+1))
  let g (x:VectorAt n) := f (paste x tw)
  have hg : IsPoly g := hf.comp ((PMap.linear plug).comp (PMap.id.prod (PMap.const tw)))
  have he : paste (fun i=>w i.castSucc) tw = w := by
    ext i
    refine Fin.lastCases ?_ (fun i=>?_) i <;> simp [paste,tw]
  refine ⟨g,hg,polynomial_ae_ne volume hg (a:=fun i=>w i.castSucc) ?_,?_⟩
  · change f _≠0; rwa [he]
  intro x hx
  have ht : IsPoly (fun t=>f (paste x t)) := hf.comp
    ((PMap.linear plug).comp ((PMap.const x).prod PMap.id))
  obtain ⟨p,hp⟩ := real_polynomial ht
  have hp0 : p≠0 := by
    intro h;apply hx;simpa [g,h] using hp tw
  apply (Polynomial.finite_setOfPred_isRoot hp0).subset
  intro t ht
  exact (hp t).symm.trans (hz _ (subset_closure ht))
#print axioms generic_scalar
end
end MF25.ChapterSix.ScalarFiber
