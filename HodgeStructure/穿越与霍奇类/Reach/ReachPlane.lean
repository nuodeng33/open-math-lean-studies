import ReachSide

namespace RelativeSp
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {β : LinearMap.BilinForm K V} {A B : Module.End K V} {x y z : V}
variable {L : Submodule K (Module.End K V)}
variable [CharZero K] {F G W U : Submodule K V}

omit [CharZero K] in
theorem combine (hf : ∀ u ∈ F, ∀ v ∈ F, S β u v ∈ L)
    (hg : ∀ u ∈ G, ∀ v ∈ G, S β u v ∈ L)
    (hp : ∀ u ∈ F, ∀ v ∈ G, S β u v ∈ L)
    (hx : x ∈ F ⊔ G) (hy : y ∈ F ⊔ G) : S β x y ∈ L := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hy
  rw [sumS,flipS β a,flipS β b,sumS,sumS]
  exact L.add_mem (L.add_mem (hf c hc a ha) (flipMem (hp a ha d hd)))
    (L.add_mem (hp c hc b hb) (hg d hd b hb))

theorem jointPlane (hb : skew β) (hl : bracketClosed L)
    (hf : ∀ u ∈ F, ∀ v ∈ F, S β u v ∈ L)
    (hg : ∀ u ∈ G, ∀ v ∈ G, S β u v ∈ L)
    (hn : ∀ x ∈ F, x ≠ 0 → ∃ y ∈ G, β x y ≠ 0)
    (hx : x ∈ F ⊔ G) (hy : y ∈ F ⊔ G) : S β x y ∈ L := by
  refine combine hf hg ?_ hx hy
  intro u hu v hv
  by_cases h : u = 0
  · rw [h,zeroS];exact L.zero_mem
  obtain ⟨w,hw,he⟩ := hn u hu h
  exact extendTest hb hl (hf _ hu _ hu) (fun z hz => hg _ hz _ hz) hw he hv

theorem firstBlock (hb : skew β) (hl : bracketClosed L)
    (ho : ∀ u ∈ F, ∀ v ∈ F, β u v = 0)
    (ha : A ∈ L) (ht : tangent β A) (hf : ∀ w ∈ F, A w = 0)
    (hx : ∀ w ∈ F, S β x w ∈ L) (hz : A x ∈ F) (h0 : A x ≠ 0)
    (J : Module.End K V) (hj : ∀ u ∈ F, ∀ v ∈ F, S β u v ∈ L → S β (J u) (J v) ∈ L)
    (hs : ∀ y ∈ G, ∃ v ∈ F, J v = y) (hm : ∀ x ∈ F, J x ∈ G)
    (hn : ∀ x ∈ F, x ≠ 0 → β (J x) x ≠ 0) :
    ∀ u ∈ F ⊔ G, ∀ v ∈ F ⊔ G, S β u v ∈ L := by
  have h := pilot hb hl ho ha ht hf hx hz (hj _ hz _ hz) (hn _ hz h0)
  have h' : ∀ u ∈ G, ∀ v ∈ G, S β u v ∈ L := by
    intro u hu v hv
    obtain ⟨r,hr,rfl⟩ := hs _ hu
    obtain ⟨s,hs',rfl⟩ := hs _ hv
    exact hj _ hr _ hs' (h _ hr _ hs')
  have hy (u : V) (hu : u ∈ F) (h0 : u ≠ 0) : ∃ v ∈ G, β u v ≠ 0 :=
    ⟨J u,hm _ hu,by rw [hb]; exact neg_ne_zero.mpr (hn _ hu h0)⟩
  exact fun _ hu _ hv => jointPlane hb hl h h' hy hu hv

end
end RelativeSp
