import ReachLink

namespace RelativeSp
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {β : LinearMap.BilinForm K V} {A B : Module.End K V} {x y z : V}
variable {L : Submodule K (Module.End K V)}

theorem spanOne {s : Set V} (h : ∀ u ∈ s, S β u y ∈ L)
    (hx : x ∈ Submodule.span K s) : S β x y ∈ L := by
  induction hx using Submodule.span_induction with
  | mem u hu => exact h _ hu
  | zero => rw [zeroS];exact L.zero_mem
  | add x y _ _ ha hb => rw [sumS];exact L.add_mem ha hb
  | smul a x _ ha => rw [scaleS];exact L.smul_mem a ha

theorem spanBoth {s t : Set V} (h : ∀ u ∈ s, ∀ v ∈ t, S β u v ∈ L)
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K t) :
    S β x y ∈ L := by
  apply spanOne _ hx
  intro u hu
  exact flipMem (spanOne (fun v hv => flipMem (h u hu v hv)) hy)

inductive Chain (β : LinearMap.BilinForm K V) (s : Set V) (x : V) : V → Prop
  | initial : Chain β s x x
  | step {y z : V} (prev : Chain β s x y) (hy : y ∈ s) (hz : z ∈ s)
      (h : β y z ≠ 0) : Chain β s x z

variable [CharZero K]

theorem propagate {s : Set V} (hb : skew β) (hl : bracketClosed L)
    (hs : ∀ u ∈ s, S β u u ∈ L) (hx : x ∈ s)
    (hp : Chain β s x y) : S β x y ∈ L := by
  induction hp with
  | initial => exact hs _ hx
  | step _ hy hz h ih => exact bridge hb hl ih (hs _ hy) (hs _ hz) h

theorem connected [FiniteDimensional K V] (hn : β.Nondegenerate) (hb : skew β)
    (hl : bracketClosed L) (s : Set V) (hs : ∀ u ∈ s, S β u u ∈ L)
    (hc : ∀ x ∈ s, ∀ y ∈ s, Chain β s x y) (ht : Submodule.span K s = ⊤)
    (ha : tangent β A) : A ∈ L := by
  apply full hn hb _ ha
  intro x y
  have h (z : V) : z ∈ Submodule.span K s := by rw [ht]; trivial
  exact spanBoth (fun u hu v hv => propagate hb hl hs hu (hc u hu v hv)) (h x) (h y)

end
end RelativeSp
