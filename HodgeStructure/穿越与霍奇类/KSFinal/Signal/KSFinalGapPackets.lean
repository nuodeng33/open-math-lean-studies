import KSFinalGapImages

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open Criterion Signal

variable {I : Type} {K : I → IntermediateField ℚ ℝ}
   (F : FamilyData K d) (h : 0<d) (hf : F.all)

include h hf

theorem mixed_free [Nonempty I] (p : Packet) (hp : Layer.passes F p) :
    Signal.mixed d*Quartic.read p*Signal.mixed d∈F.maps ↔ p∈F.products := by
  rw [← Criterion.arbitrary F hp.1,F.common_eq (F.all_complete hf)]
  constructor
  · intro hm
    have ht : Quartic.read p∈candidateSpace h.ne' := by
      refine ⟨⟨?_,common_equivariant F h hf p hp⟩,hm⟩
      change Alt (kernel χ (measure χ skew p))
      rw [kernel_read χ skew hp.1]
      exact hp.1
    rw [forced_space _ h] at ht
    exact ht.2
  intro hm
  have he := mixed_background h.ne'
  exact (background ℝ d).mul_mem ((background ℝ d).mul_mem he hm) he

theorem tested [Nonempty I] (p : Packet) (hp : Layer.passes F p) :
    Signal.encode hd B (Quartic.read p)=0 ↔ p∈F.products := by
  rw [zero_test hd B _ (common_equivariant F h hf p hp),← F.common_eq (F.all_complete hf),
    mixed_free F h hf p hp]

/-- A single arbitrary exceptional rational four-form is sufficient
    for one literal call to the eight-axis target. -/
theorem one_exceptional [Nonempty I] (p : Packet) (hp : Layer.passes F p) :
    (∃ T∈F.maps, ∃ U∈F.maps, ∃ V∈F.maps, wanted d=T+U*Quartic.read p*V) ↔
    p∉F.products := by
  have hh : ∀ q∈({p} : Set Packet), Layer.passes F q := by simpa
  have he := (circuit_law F h hf {p} hh).2.2.2
  simpa [chosen,mixed_free F h hf p hp] using he

theorem packet_law [Nonempty I] (W : Set Packet) (hw : ∀ p∈W, Layer.passes F p) :
    (observable F W ↔ ∃ p∈W, p∉F.products) ∧
    (chosen F W ↔ ∃ p∈W, p∉F.products) ∧
    (wanted d∈many F W ↔ ∃ p∈W, p∉F.products) ∧
    (better (many F W) (wanted d) ↔ ∃ p∈W, p∉F.products) ∧
    (threshold (many F W) (wanted d) ↔ ∀ p∈W, p∈F.products) := by
  obtain ⟨ha,hb,hc,he,_⟩ := selection F h hf W hw
  have ht : chosen F W ↔ ∃ p∈W, p∉F.products := by
    constructor
    · rintro ⟨p,hp,hm⟩
      exact ⟨p,hp,(one_exceptional F h hf p (hw _ hp)).mp hm⟩
    rintro ⟨p,hp,hm⟩
    exact ⟨p,hp,(one_exceptional F h hf p (hw _ hp)).mpr hm⟩
  have hu := ha.trans ht
  refine ⟨hu,ht,hb.symm.trans hu,hc.symm.trans hu,he.symm.trans (hu.not.trans ?_)⟩
  simp

end Gap
end
end KSFinal
