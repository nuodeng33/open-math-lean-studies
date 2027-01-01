import ProbeLine

namespace KSProbe
open scoped Classical
variable {K I P : Type} [Field K] [Fintype I] [Fintype P]

/-- Compare the two lists of rank-one coefficients. -/
def term (f : K) (x c : I → K) (l : I → P → K) (V U : Module.End K (P → K)) :
    I → Matrix P P K :=
  fun i => part (scale f (x i) (c i)) (V (l i)) (U (l i))

theorem countLines (f g : K) (x c : I → K) (l : I → P → K)
    (V U : Module.End K (P → K))
    (hf : f ≠ 0) (hg : g ≠ 0) (hd : f ^ 2 ≠ g ^ 2)
    (hs : ∀ i, f ^ 2 ≠ x i) (ht : ∀ i, g ^ 2 ≠ x i)
    (hc : ∀ i, c i ≠ 0) (hx : Function.Injective x) :
    Fintype.card {i : I // l i ≠ 0 ∧
      term f x c l 1 1 i = term g x c l V U i} ≤ Fintype.card P := by
  let J := {i : I // l i ≠ 0 ∧ term f x c l 1 1 i = term g x c l V U i}
  have hi : Function.Injective (fun i : J => ratio f g (x i.val)) := by
    intro i j e
    exact Subtype.ext <| hx <| ratioInj _ _ _ _ hf hg (hs i.val) (hs j.val) hd e
  have he (i : J) : Module.End.HasEigenvector (V.comp U) (ratio f g (x i.val)) (l i.val) :=
    detect _ _ _ _ _ _ _ hf hg (hs i.val) (ht i.val) (hc i.val) i.property.1
      i.property.2
  have hind := Module.End.eigenvectors_linearIndependent' (V.comp U)
    (fun i : J => ratio f g (x i.val)) hi (fun i : J => l i.val) he
  simpa only [Module.finrank_fintype_fun_eq_card] using hind.fintype_card_le_finrank

theorem partitionCount {W : Type} (l : I → P → K) (a d : I → W) :
    Fintype.card I ≤ Fintype.card {i : I // l i = 0} +
      (Fintype.card {i : I // a i ≠ d i} +
      Fintype.card {i : I // l i ≠ 0 ∧ a i = d i}) := by
  let J := {i : I // l i = 0} ⊕
    ({i : I // a i ≠ d i} ⊕ {i : I // l i ≠ 0 ∧ a i = d i})
  let visit : I → J := fun i =>
    if h : l i = 0 then .inl ⟨i,h⟩
    else if u : a i = d i then .inr (.inr ⟨i,h,u⟩)
    else .inr (.inl ⟨i,u⟩)
  let back : J → I := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have inv : Function.LeftInverse back visit := by
    intro i
    dsimp only [visit]
    split
    · rfl
    · split <;> rfl
  simpa only [J, Fintype.card_sum] using Fintype.card_le_of_injective visit inv.injective

end KSProbe
