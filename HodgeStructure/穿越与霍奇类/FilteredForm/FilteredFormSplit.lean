import FilteredFormBase

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)

theorem representatives {x : E} {F : Submodule 𝕜 E}
    (hx : x ∈ D.carrier) (h : ∀ y ∈ D.carrier ⊓ F, D.pair x y = 0) :
    ∃ z ∈ D.carrier, D.pair z ∈ F.dualAnnihilator ∧ D.proj z = D.proj x := by
  obtain ⟨b,hb,c,hc,he⟩ := split_form (D.pair x) h
  obtain ⟨v,hv⟩ := D.onto b
  obtain ⟨hm,hz⟩ := D.small v (by rw [hv]; exact hb)
  refine ⟨x-v,D.carrier.sub_mem hx hm,?_,by rw [map_sub,hz,sub_zero]⟩
  rw [map_sub,hv,← he,add_sub_cancel_left]
  exact hc

end FilteredForm
