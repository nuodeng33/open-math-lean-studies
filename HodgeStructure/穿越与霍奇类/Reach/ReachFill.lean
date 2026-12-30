import ReachPlane

namespace RelativeSp
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {β : LinearMap.BilinForm K V} {A B : Module.End K V} {x y z : V}
variable {L : Submodule K (Module.End K V)}
variable [CharZero K] {F G W U : Submodule K V}

theorem spread (hb : skew β) (hl : bracketClosed L)
    (hw : ∀ y ∈ W, ∀ z ∈ W, S β y z ∈ L)
    (ho : ∀ z ∈ W, β z x = 0) (hs : S β x y ∈ L)
    (hz : z ∈ W) (hn : β z y ≠ 0) :
    ∀ u ∈ W, S β x u ∈ L := by
  intro u hu
  have get (w : V) (hh : w ∈ W) (h : β w y ≠ 0) : S β x w ∈ L :=
    flipMem (diagonalAction hb hl (hw _ hh _ hh) h (flipMem hs) (ho w hh))
  by_cases h : β u y = 0
  · have he := get (u+z) (W.add_mem hu hz) (by rwa [map_add,LinearMap.add_apply,h,zero_add])
    rw [flipS,sumS] at he
    exact flipMem ((L.add_mem_iff_left (flipMem (get _ hz hn))).mp he)
  · exact get _ hu h

omit [CharZero K] in
theorem oldBlock (hb : skew β) (hl : bracketClosed L)
    (hw : ∀ y ∈ W, ∀ z ∈ W, S β y z ∈ L)
    (hu : ∀ y ∈ U, ∀ z ∈ W, S β y z ∈ L)
    (ho : ∀ w ∈ W, ∀ x ∈ U, β w x = 0)
    {w : V} (hz : z ∈ W) (hw' : w ∈ W) (hn : β z w ≠ 0) :
    ∀ a ∈ U, ∀ b ∈ U, S β a b ∈ L := by
  intro a ha b hb'
  have h := action hl (hu _ ha _ hz) (symplectic hb _ _) (hu _ hb' _ hw')
  rw [applyS,ho _ hz _ hb',zero_smul,add_zero,applyS,hb a w,ho _ hw' _ ha,
      neg_zero,zero_smul,zero_add,scaleS,scaleS,add_comm] at h
  exact removeFirst hn h (hw _ hz _ hw')

def touched (L : Submodule K (Module.End K V)) (β : LinearMap.BilinForm K V)
    (W : Submodule K V) : Set V :=
  {x | ∃ y ∈ W, y ≠ 0 ∧ S β x y ∈ L}

theorem mapsTouch (hl : bracketClosed L) (hw : ∀ y ∈ W, ∀ z ∈ W, S β y z ∈ L)
    (ha : A ∈ L) (ht : tangent β A) (hy : y ∈ W) (hne : A y ≠ 0) :
    A y ∈ touched L β W := by
  have h : y ≠ 0 := fun he => hne (by rw [he,map_zero])
  exact ⟨y,hy,h,twiceAct hl ha ht (hw _ hy _ hy)⟩

end
end RelativeSp
