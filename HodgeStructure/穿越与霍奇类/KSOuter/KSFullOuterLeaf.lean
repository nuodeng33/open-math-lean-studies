import KSFullOuterLive

namespace KSOuter.Atlas
open KSSeed Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (S : Shape I B) (t : Ambient B) (m : I → LatticeMap)
    (v : I → Pair) (b : I → Bool) (L : Multiplier B)

def leaf := Set.range (observed S t)

omit [Fintype I] [DecidableEq I] in
theorem onLeaf (z : Ambient B) (h : S.onSupport t z) :
    project z ∈ leaf S t := by
  obtain ⟨x,hx⟩ := S.allSupport h
  exact ⟨x,congrArg project hx⟩

theorem simpleMatrix (G : Base B → Tensor I)
    (h : regularOn (S.factors m v b) L S t G) :
    ∃ c : ℂ, ∀ z ∈ leaf S t, G z = c • (1:Tensor I) := by
  let f := onCover (S.factors m v b) L G
  have p : Commutes (S.transported t m v b) 1 (f ∘ S.parameter t) := by
    refine ⟨sectionsEntire _ _ _ _ G h,?_⟩
    intro a z
    have q := natural (S.factors m v b) L G (S.shifted a) (S.parameter t z)
    rw [←S.atShift,S.matchesAt] at q
    rw [one_smul]
    exact q
  obtain ⟨c,hc⟩ := p.oneScalar (rowSplit _ S.reduceDual m (S.changedOffset t v) b) one_pos
  refine ⟨c,?_⟩
  rintro _ ⟨z,rfl⟩
  exact constantOnImage _ _ G (S.parameter t z) c (hc z)

def leafSimple : Prop :=
  let F := S.factors m v b
  ∀ f : ∀ x, EndFibre F L x, holomorphicOn F L S t f →
    ∃ c : ℂ, ∀ x ∈ leaf S t, ∀ z : (bundle F L).Fiber x, f x z = c • z

theorem trueLeaf : leafSimple S t m v b L := by
  intro f e
  choose G hG using fun x => operatorOnto (f x)
  let F := S.factors m v b
  have a : regularOn F L S t G := by
    have k : sectionMap F L G ∘ observed S t =
        (fun x => TotalSpace.mk' (Op I) (observed S t x) (f (observed S t x)) :
          Ambient B → TotalSpace (Op I) (EndFibre F L)) := by
      funext x
      rw [Function.comp_apply,sectionMap,hG]
    rw [regularOn,k]
    exact e
  obtain ⟨c,hc⟩ := simpleMatrix S t m v b L G a
  refine ⟨c,fun x hx z => ?_⟩
  have p (A : Op I) (hA : operator (G x) = A) (w : Column I) : A w = c • w := by
    rw [←hA,hc x hx,eval,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact p _ (hG x) z

end
end KSOuter.Atlas