import KSFinalPgReach

namespace KSFinal
namespace PolarGap

variable {g : ℕ}

variable {P : Profile}

def endpoints (P : Profile) (u v : ℤ) :=
  u≤v ∧ P.good u ∧ P.good v ∧ P.projection u=0 ∧ P.projection v=P.degree*P.rank

theorem near_ends (h : dense P g) :
    ∃ u v, endpoints P u v ∧ v-u≤spanLength P g := by
  let s := atStep P g (P.rank-1)
  obtain ⟨u,h1,h2,hu⟩ := h (P.start-g)
  obtain ⟨v,h3,h4,hv⟩ := h (s+P.delay)
  have hz := P.upper u
  have he : P.visible u=0 :=
    Nat.eq_zero_of_le_zero ((P.monotone (show u≤P.start by omega)).trans_eq P.before)
  rw [he,Nat.mul_zero] at hz
  have hl := (P.lower s).trans (P.increasing h3)
  have hx : P.visible s=P.rank := full h
  rw [hx] at hl
  have ht := (P.upper v).trans (Nat.mul_le_mul_left _ (P.visible_le v))
  refine ⟨u,v,⟨?_,hu,hv,Nat.eq_zero_of_le_zero hz,le_antisymm ht hl⟩,?_⟩
  · unfold s at h3
    rw [atStep] at h3
    omega
  unfold s at h4
  rw [atStep] at h4
  rw [spanLength]
  omega

theorem bracket (h : dense P g) :
    ∃ u v, endpoints P u v ∧ v-u≤((P.rank*width P g:ℕ):ℤ)+1 := by
  obtain ⟨u,v,he,hh⟩ := near_ends h
  have := span_upper P g
  exact ⟨u,v,he,by omega⟩

end PolarGap
end KSFinal
