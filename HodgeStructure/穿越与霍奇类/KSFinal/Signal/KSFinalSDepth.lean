import KSFinalSSlots

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable {I : Type} {K : I → IntermediateField ℚ ℝ} (F : FamilyData K d)

def many (W : Set Packet) := circuits F.maps (Quartic.read '' W)

def chosen (W : Set Packet) := ∃ p∈W, ∃ T∈F.maps, ∃ U∈F.maps, ∃ V∈F.maps,
    wanted d=T+U*Quartic.read p*V

def observable (W : Set Packet) :=
  observedQ∈(F.products ⊔ Layer.orbit (Criterion.joint F) W)

theorem chosen_iff (W : Set Packet) :
    chosen F W ↔ single F.maps (Quartic.read '' W) (wanted d) := by
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ⟨_,⟨p,hp,rfl⟩,hq⟩
  rintro ⟨_,⟨p,hp,rfl⟩,hq⟩
  exact ⟨p,hp,hq⟩

theorem chosen_depth (W : Set Packet) (h : chosen F W) :
    wanted d∈Layer.depth F W := by
  obtain ⟨p,hp,T,hT,U,hU,V,hV,he⟩ := h
  rw [he,mul_assoc]
  exact (Layer.depth F W).add_mem (Layer.known F W hT)
    (Submodule.subset_span (Or.inr ⟨p,hp,U,hU,V,hV,rfl⟩))

theorem depth_many (W : Set Packet) :
    Layer.depth F W ≤ (many F W).toSubmodule := by
  apply Submodule.span_le.mpr
  intro M hm
  have he : F.maps≤many F W := background_le _ _
  rcases hm with hm|⟨p,hp,a,ha,b,hb,rfl⟩
  · exact he hm
  have ht : Quartic.read p∈many F W :=
    Algebra.subset_adjoin (Or.inr ⟨p,hp,rfl⟩)
  exact (many F W).mul_mem (he ha) ((many F W).mul_mem ht (he hb))

theorem circuit_law (hd : 0<d) (h : F.all) (W : Set Packet)
    (hw : ∀ p∈W, Layer.passes F p) :
    (chosen F W ↔ wanted d∈many F W) ∧
    (chosen F W ↔ better (many F W) (wanted d)) ∧
    (¬ chosen F W ↔ threshold (many F W) (wanted d)) ∧
    (chosen F W ↔ ∃ p∈W, mixed d*Quartic.read p*mixed d∉F.maps) := by
  have hh : ∀ M∈Quartic.read '' W, M∈equivariant (system hd.ne') 0 := by
    rintro _ ⟨p,hp,rfl⟩
    exact common_equivariant F hd h p (hw _ hp)
  obtain ⟨ha,hb,hc,ht⟩ := sharp_law hd.ne' _ hh
  rw [chosen_iff,many,F.common_eq (F.all_complete h)]
  refine ⟨ha.trans hb.symm,ha.trans hc.symm,ha.not.trans (not_not.trans ht.symm),ha.trans ?_⟩
  constructor
  · intro hn
    by_contra! he
    apply hn
    rintro _ ⟨p,hp,rfl⟩
    exact he p hp
  rintro ⟨p,hp,hp'⟩ he
  exact hp' (he _ ⟨p,hp,rfl⟩)

/-- Unlimited computations, parallel depth one, and a single read agree
    for this target. The orbit test uses the complete common algebra. -/
theorem selection [Nonempty I] (hd : 0<d) (h : F.all) (W : Set Packet)
    (hw : ∀ p∈W, Layer.passes F p) :
    (observable F W ↔ chosen F W) ∧
    (observable F W ↔ wanted d∈many F W) ∧
    (observable F W ↔ better (many F W) (wanted d)) ∧
    (¬ observable F W ↔ threshold (many F W) (wanted d)) ∧
    (observable F W ↔ ∃ p∈W, mixed d*Quartic.read p*mixed d∉F.maps) := by
  obtain ⟨ha,hb,hc,ht⟩ := circuit_law F hd h W hw
  have ho : observable F W ↔ chosen F W := by
    rw [observable,← Layer.projector F hd.ne' W hw]
    exact ⟨fun hh => ha.mpr (depth_many F W hh),chosen_depth F W⟩
  exact ⟨ho,ho.trans ha,ho.trans hb,ho.not.trans hc,ho.trans ht⟩

theorem member [Nonempty I] (hd : 0<d) (h : F.all) (W : Set Packet)
    (hw : ∀ p∈W, Layer.passes F p) :
    observable F W ↔ ∃ p∈W, observable F {p} := by
  have hs (p) (hp : p∈W) : observable F {p} ↔ chosen F {p} := by
    refine (selection F hd h {p} ?_).1
    rintro q hq
    rw [Set.mem_singleton_iff] at hq
    exact hq.symm ▸ hw _ hp
  rw [(selection F hd h W hw).1]
  constructor
  · rintro ⟨p,hp,hh⟩
    exact ⟨p,hp,(hs p hp).mpr ⟨p,Set.mem_singleton _,hh⟩⟩
  rintro ⟨p,hp,hh⟩
  obtain ⟨q,hq,hq'⟩ := (hs p hp).mp hh
  rw [Set.mem_singleton_iff] at hq
  exact ⟨q,hq.symm ▸ hp,hq'⟩

end Signal
end
end KSFinal
