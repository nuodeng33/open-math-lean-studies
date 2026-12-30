import ReachFill

namespace RelativeSp
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {β : LinearMap.BilinForm K V} {A B : Module.End K V} {x y z : V}
variable {L : Submodule K (Module.End K V)}
variable [CharZero K] {F G W U : Submodule K V}
def oblique (L : Submodule K (Module.End K V)) (β : LinearMap.BilinForm K V)
    (W : Submodule K V) : Set V :=
  {x | ∃ A ∈ L, tangent β A ∧ ∃ w ∈ W, A w = x}

theorem crosses (hb : skew β) (hl : bracketClosed L)
    (hw : ∀ y ∈ W, ∀ z ∈ W, S β y z ∈ L)
    (hn : ∀ y ∈ W, y ≠ 0 → ∃ z ∈ W, β z y ≠ 0)
    (ho : ∀ w ∈ W, ∀ x ∈ U, β w x = 0)
    (hs : U ≤ Submodule.span K (↑U ∩ (touched L β W ∪ oblique L β W))) :
    ∀ a ∈ U, ∀ b ∈ W, S β a b ∈ L := by
  intro a ha b hB
  apply spanOne _ (hs ha)
  rintro u ⟨hu,ht⟩
  by_cases h : u = 0
  · rw [h,zeroS];exact L.zero_mem
  have he : u ∈ touched L β W := by
    rcases ht with hx|⟨T,hT,hT',w,ht,rfl⟩
    · exact hx
    · exact mapsTouch hl hw hT hT' ht h
  obtain ⟨y,hy,hy',hh⟩ := he
  obtain ⟨z,hz,hzy⟩ := hn y hy hy'
  exact spread hb hl hw (fun w h => ho w h u hu) hh hz hzy _ hB

theorem blockResult (hb : skew β) (hl : bracketClosed L)
    (hw : ∀ y ∈ W, ∀ z ∈ W, S β y z ∈ L)
    (hn : ∀ y ∈ W, y ≠ 0 → ∃ z ∈ W, β z y ≠ 0)
    (ho : ∀ w ∈ W, ∀ x ∈ U, β w x = 0)
    (hs : U ≤ Submodule.span K (↑U ∩ (touched L β W ∪ oblique L β W)))
    (hw0 : ∃ w ∈ W, w ≠ 0) :
    ∀ x ∈ U ⊔ W, ∀ y ∈ U ⊔ W, S β x y ∈ L := by
  obtain ⟨w,h1,h2⟩ := hw0
  obtain ⟨z,h3,h4⟩ := hn _ h1 h2
  have hp := crosses hb hl hw hn ho hs
  have hu := oldBlock hb hl hw hp ho h3 h1 h4
  exact fun _ hx _ hy => combine hu hw hp hx hy

theorem singleBlock (hb : skew β) (hl : bracketClosed L)
    (ho : ∀ u ∈ F, ∀ v ∈ F, β u v = 0)
    (ha : A ∈ L) (ht : tangent β A) (hf : ∀ w ∈ F, A w = 0)
    (hx : ∀ w ∈ F, S β x w ∈ L) (hz : A x ∈ F) (h0 : A x ≠ 0)
    (J : Module.End K V) (hj : ∀ u ∈ F, ∀ v ∈ F, S β u v ∈ L → S β (J u) (J v) ∈ L)
    (hs : ∀ y ∈ G, ∃ v ∈ F, J v = y) (hm : ∀ x ∈ F, J x ∈ G)
    (hn : ∀ x ∈ F, x ≠ 0 → β (J x) x ≠ 0)
    (hd : W = F ⊔ G)
    (hn' : ∀ y ∈ W, y ≠ 0 → ∃ z ∈ W, β z y ≠ 0)
    (ho' : ∀ w ∈ W, ∀ x ∈ U, β w x = 0)
    (hs' : U ≤ Submodule.span K (↑U ∩ (touched L β W ∪ oblique L β W))) :
    ∀ a ∈ U ⊔ W, ∀ b ∈ U ⊔ W, S β a b ∈ L := by
  subst W
  exact blockResult hb hl (firstBlock hb hl ho ha ht hf hx hz h0 J hj hs hm hn)
    hn' ho' hs' ⟨A x,Submodule.mem_sup_left hz,h0⟩

end
end RelativeSp
