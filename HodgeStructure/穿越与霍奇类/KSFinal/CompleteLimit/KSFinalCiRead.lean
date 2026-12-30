import KSFinalCiPair

namespace KSFinal
namespace CompleteLimit

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

namespace Pair
variable (R : Pair G V)

theorem reads (φ : V →+ M) :
    (∀ g : G, φ (g • R.torus) ∈ S) ↔ ∀ v ∈ R.van, φ v ∈ S := by
  constructor
  · intro h v hv
    rw [R.lattice] at hv
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      exact h g
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ ih jk => rw [map_add]; exact S.add_mem ih jk
    | neg _ _ ih => rw [map_neg]; exact S.neg_mem ih
  · exact fun h g ↦ h _ (R.stable R.spans g)

lemma vanishing (φ : V →+ M) (h : ∀ g : G, φ (g • R.torus) = 0) :
    ∀ v ∈ R.van, φ v = 0 := by
  simpa only [AddSubgroup.mem_bot] using
    ((R.reads (S := ⊥) φ).mp (fun g ↦ AddSubgroup.mem_bot.mpr (h g)))

/-- Pulling a coefficient through the integral pairing uses no inverse. -/
theorem primitive (z : M) :
    (∀ v ∈ R.van, R.q v R.sphere • z ∈ S) ↔ z ∈ S := by
  constructor
  · intro h
    have hh := h R.torus R.spans
    rwa [R.once, one_zsmul] at hh
  · exact fun h _ _ ↦ S.zsmul_mem h _

end Pair

end CompleteLimit
end KSFinal
