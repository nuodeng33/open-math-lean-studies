import Deck481
import Lift481

/-! The change of sheets on singular simplices of a topological double cover. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits TauCeti.TopCat Function
open scoped Simplicial

theorem swap_lift_simplex {E X : TopCat.{0}} (p : E ⟶ X) (s : E ⟶ E)
    (hp : IsCoveringMap p) (hs : ∀ x, p (s x) = p x)
    (hf : ∀ x y, p x = p y → x = y ∨ x = s y)
    (n : SimplexCategoryᵒᵖ) (x y : (TopCat.toSSet.obj E).obj n)
    (h : (TopCat.toSSet.map p).app n x = (TopCat.toSSet.map p).app n y) :
    x = y ∨ x = (TopCat.toSSet.map s).app n y := by
  let a := SimplexCategory.toTopInitialVertex.{0} n.unop
  have he : p ∘ simplexMap x = p ∘ simplexMap y := by
    have hm := congrArg (simplexMap (X := X) (n := n)) h
    rw [simplexMap_app, simplexMap_app] at hm
    exact funext fun z => DFunLike.congr_fun hm z
  rcases hf _ _ (congrFun he a) with h₁ | h₁
  · have hxy := hp.eq_of_comp_eq (simplexMap x).continuous (simplexMap y).continuous he a h₁
    exact Or.inl (simplexMap_injective (ContinuousMap.ext (congrFun hxy)))
  · right
    apply simplexMap_injective
    rw [simplexMap_app]
    have he' : p ∘ simplexMap x = p ∘ s.hom.comp (simplexMap y) :=
      funext fun z => (congrFun he z).trans (hs _).symm
    exact ContinuousMap.ext (congrFun (hp.eq_of_comp_eq (simplexMap x).continuous
      (s.hom.comp (simplexMap y)).continuous he' a h₁))

theorem swap_involutive_simplex {E : TopCat.{0}} (s : E ⟶ E) (hs : Involutive s)
    (n : SimplexCategoryᵒᵖ) : Involutive ((TopCat.toSSet.map s).app n) := by
  intro x
  apply simplexMap_injective
  rw [simplexMap_app, simplexMap_app]
  exact ContinuousMap.ext fun z => hs _

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

theorem rel_kernel_swap {E X : TopCat.{0}} (p : E ⟶ X) (s : E ⟶ E)
    (hp : IsCoveringMap p) (ho : Surjective p)
    (hs : ∀ x, p (s x) = p x) (hi : Involutive s)
    (hf : ∀ x y, p x = p y → x = y ∨ x = s y)
    (D : Set X) (hD : Set.MapsTo s (p ⁻¹' D) (p ⁻¹' D)) :
    let r := TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap p (B := p ⁻¹' D) (B' := D) (fun _ h => h)) R
    let d := TopPair.singularChainComplexMap (TopPair.ofSubsetMap s hD) R
    kernel.ι r ≫ d = -kernel.ι r := by
  intro r d
  apply kernel_deck_neg
  intro n
  let p' := TopPair.ofSubsetMap p (B := p ⁻¹' D) (B' := D) (fun _ h => h)
  let d' := TopPair.ofSubsetMap s hD
  refine relative_trace R (TopPair.toSSetPair.map p') (TopPair.toSSetPair.map d') n
    ?_ (lift_simplices p hp ho _) (swap_involutive_simplex s hi _)
    (swap_lift_simplex p s hp hs hf _)
  have hp' : IsCoveringMap (TopPair.Hom.snd p') := hp.restrictPreimage D
  have ho' : Surjective (TopPair.Hom.snd p') := by
    intro y
    obtain ⟨x, hx⟩ := ho y.val
    have hy : p x ∈ D := hx.symm ▸ y.property
    exact ⟨⟨x, hy⟩, Subtype.ext hx⟩
  change Epi ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.snd p')) R).f n)
  constructor
  intro T f g hfg
  apply SSet.chainComplex_hom_ext
  intro σ
  obtain ⟨τ, rfl⟩ := lift_simplices (TopPair.Hom.snd p') hp' ho' _ σ
  rw [← SSet.ι_chainComplexMap_f_assoc, ← SSet.ι_chainComplexMap_f_assoc, hfg]

#print axioms swap_lift_simplex
#print axioms swap_involutive_simplex
#print axioms rel_kernel_swap
end MultiplicationBudget.DropUnion.Twisted481
