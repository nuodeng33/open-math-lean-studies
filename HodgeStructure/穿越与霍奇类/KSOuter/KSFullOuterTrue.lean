import KSFullOuterLift

namespace KSOuter.Atlas
open KSSeed Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]

theorem operatorOnto (f : Op I) : ∃ A, operator A = f := by
  refine ⟨f.toLinearMap.toMatrix',?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change (f.toLinearMap.toMatrix'.mulVecLin) v = _
  rw [LinearMap.mulVecLin_toMatrix']
  rfl

variable (F : I → Slot B) (L : Multiplier B)

def Holo (f : ∀ x, EndFibre F L x) : Prop :=
  ContMDiff 𝓘(ℂ,Ambient B) (𝓘(ℂ,Ambient B).prod 𝓘(ℂ,Op I)) ω
    (fun x => TotalSpace.mk' (Op I) x (f x) :
      Base B → TotalSpace (Op I) (EndFibre F L))

def Simple : Prop :=
  ∀ f : ∀ x, EndFibre F L x, Holo F L f →
    ∃ c : ℂ, ∀ x, ∀ v : (bundle F L).Fiber x, f x v = c • v

theorem onMatrices (s : ∀ i, Splits F i) (G : Base B → Tensor I) (e : isAnalytic F L G) :
    ∃ c : ℂ, ∀ x, G x = c • (1:Tensor I) := by
  have p : Commutes F 1 (onCover F L G) := by
    refine ⟨entire F L G e,?_⟩
    intro a x
    rw [one_smul]
    exact natural F L G a x
  obtain ⟨c,hc⟩ := p.oneScalar s one_pos
  exact ⟨c,fun x => (reads F L G x).symm.trans (hc _)⟩

theorem onSections (s : ∀ i, Splits F i) : Simple F L := by
  intro f e
  choose G hG using fun x => operatorOnto (f x)
  have a : isAnalytic F L G := by
    have m : sectionMap F L G =
      (fun x => TotalSpace.mk' (Op I) x (f x) :
        Base B → TotalSpace (Op I) (EndFibre F L)) := by
      funext x
      rw [sectionMap,hG]
    rw [isAnalytic,m]
    exact e
  obtain ⟨c,hc⟩ := onMatrices F L s G a
  refine ⟨c,fun x v => ?_⟩
  have a' (E : Op I) (e' : operator (G x) = E) (w : Column I) : E w = c • w := by
    rw [←e',hc x,eval,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact a' _ (hG x) v

theorem fullRows (R : I → B → ℤ) (h : LinearIndependent ℚ (Q R).row)
    (m : I → LatticeMap) (z : I → Pair) (b : I → Bool) :
    Simple (fun j => slot (R j) (m j) (z j) (b j)) L := by
  obtain ⟨d⟩ := fromIndependent R h
  exact onSections _ _ (rowSplit R d _ _ _)

variable [DecidableEq B]

theorem onProduct (S : Shape I B)
    (t : Ambient B) (m : I → LatticeMap) (v : I → Pair) (b : I → Bool) :
    Simple (S.transported t m v b) L :=
  onSections _ _ (rowSplit _ S.reduceDual m (S.changedOffset t v) b)

theorem pairChart (s t : Vertex)
    (u : Ambient (Fin 4 ⊕ Fin 4)) (v : (active s ⊕ active t) → Pair)
    (l : Multiplier (Fin 4 ⊕ Fin 4)) :
    let F := (pair s t).transported u (jointSeeds s t) v (handed s t)
    ContMDiffVectorBundle ω (Column (active s ⊕ active t))
      (bundle F l).Fiber 𝓘(ℂ,Ambient (Fin 4 ⊕ Fin 4)) ∧
    (∀ x, Module.finrank ℂ ((bundle F l).Fiber x) =
      2^(4-2*level s) * 2^(4-2*level t)) ∧ Simple F l ∧ (pair s t).property := by
  refine ⟨vector _ _,?_,onProduct _ _ _ _ _ _,allPairs s t⟩
  intro x
  rw [dimension]
  simp [active,pow_add]

end
end KSOuter.Atlas