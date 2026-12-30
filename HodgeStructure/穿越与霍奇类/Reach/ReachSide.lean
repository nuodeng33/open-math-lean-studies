import ReachGraph

namespace RelativeSp
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {β : LinearMap.BilinForm K V} {A B : Module.End K V} {x y z : V}
variable {L : Submodule K (Module.End K V)}
variable [CharZero K] {F G W U : Submodule K V}

theorem expanded (hb : skew β) (hl : bracketClosed L)
    (hy : S β y y ∈ L) (hzy : S β y z ∈ L)
    (hx : S β z x ∈ L) (hn : β y z ≠ 0) : S β y x ∈ L := by
  have h := action hl hy (symplectic hb _ _) hx
  simp only [applyS,←add_smul,scaleS] at h
  exact removeFirst (show β y z + β y z ≠ 0 by
    rw [←two_mul]; exact mul_ne_zero two_ne_zero hn) h hzy

theorem wholeSide (hb : skew β) (hl : bracketClosed L)
    (ho : ∀ u ∈ F, ∀ v ∈ F, β u v = 0)
    (hz : z ∈ F) (hy : S β y y ∈ L) (hn : β y z ≠ 0)
    (hw : ∀ w ∈ F, S β z w ∈ L) :
    ∀ u ∈ F, ∀ v ∈ F, S β u v ∈ L := by
  have hzy : S β y z ∈ L := neighbours hb hl hy (hw _ hz) hn
  intro u hu v hv
  have hya := expanded hb hl hy hzy (hw _ hu) hn
  have h := action hl hya (symplectic hb _ _) (hw _ hv)
  simp only [applyS,ho _ hu _ hz,ho _ hu _ hv,zero_smul,add_zero,scaleS] at h
  exact removeFirst hn h (flipMem (hw _ hu))

theorem pilot (hb : skew β) (hl : bracketClosed L)
    (ho : ∀ u ∈ F, ∀ v ∈ F, β u v = 0)
    (ha : A ∈ L) (ht : tangent β A) (hf : ∀ w ∈ F, A w = 0)
    (hx : ∀ w ∈ F, S β x w ∈ L) (hz : A x ∈ F)
    (hy : S β (A x) (A x) ∈ L → S β y y ∈ L) (hn : β y (A x) ≠ 0) :
    ∀ u ∈ F, ∀ v ∈ F, S β u v ∈ L := by
  have hh (w : V) (hw : w ∈ F) : S β (A x) w ∈ L :=
    oneSide hl ha ht (hx _ hw) (hf _ hw)
  exact wholeSide hb hl ho hz (hy (hh _ hz)) hn hh

theorem extendTest (hb : skew β) (hl : bracketClosed L)
    (hx : S β x x ∈ L) (hw : ∀ w ∈ W, S β w w ∈ L)
    (hy : y ∈ W) (hn : β x y ≠ 0)
    (hz : z ∈ W) : S β x z ∈ L := by
  by_cases h : β x z = 0
  · have he := neighbours hb hl hx (hw _ (W.add_mem hz hy))
      (show β x (z+y) ≠ 0 by rwa [map_add,h,zero_add])
    rw [flipS,sumS] at he
    exact flipMem ((L.add_mem_iff_left (flipMem (neighbours hb hl hx (hw _ hy) hn))).mp he)
  · exact neighbours hb hl hx (hw _ hz) h

end
end RelativeSp
