import KSFinalGapMoment

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open Criterion

def both (d : ℚ) : Actual.O →ₗ[ℚ] Actual.O :=
  (LinearMap.mulRight ℚ (Signal.mixed d)).comp (LinearMap.mulLeft ℚ (Signal.mixed d))

def compatibleSpace (d : ℚ) := (alternating KSFull.C).comap (kernel χ) ⊓
  (background ℝ d).toSubmodule

def candidateSpace := (alternating KSFull.C).comap (kernel χ) ⊓
  (Signal.equivariant (system hd) 0).toSubmodule ⊓
  (background ℝ d).toSubmodule.comap (both d)

def extract := Quartic.readMap.comp
  ((unpack χ).comp (LinearMap.mulRight ℚ (removed hd B)))

theorem extract_val (M : Actual.O) :
    extract hd B M=Quartic.read (unpack χ (M*removed hd B)) := rfl

theorem extraction_alternating (M : Actual.O) : Alt (unpack χ M) :=
  (alternating KSFull.C).smul_mem _ (alt_alternating (kernel χ M))

theorem extraction_free (h : 0<d) (M : Actual.O) (hm : M∈background ℝ d) :
    Quartic.read (unpack χ M)∈background ℝ d := by
  obtain ⟨F,hF⟩ := rationals_four h
  rw [← F.common_eq (F.all_complete hF),← Criterion.maps_eq F] at hm ⊢
  exact product_free χ skew (joint F) (image_free χ skew (joint F) (joint_invariant F) hm)

theorem inclusion : compatibleSpace d≤candidateSpace hd := by
  intro M hm
  have ht : M∈background ℝ d := hm.2
  have he := Signal.mixed_background hd
  exact ⟨⟨hm.1,Signal.all_equivariant hd ht⟩,
    (background ℝ d).mul_mem ((background ℝ d).mul_mem he ht) he⟩

theorem extracts (h : 0<d) (M : Actual.O) (hm : M∈candidateSpace hd) :
    extract hd B M∈compatibleSpace d := by
  rw [extract_val]
  refine ⟨?_,extraction_free h _ (removable hd B M hm.1.2 hm.2)⟩
  change Alt (kernel χ (measure χ skew _))
  rw [kernel_read χ skew (extraction_alternating _)]
  exact extraction_alternating _

theorem zero_forces (M : Actual.O) (hm : extract hd B M=0) :
    unpack χ (M*removed hd B)=0 := by
  have hh := congrArg (kernel χ) hm
  rw [extract_val,kernel_read χ skew (extraction_alternating _),map_zero] at hh
  exact hh

/-- For an alternating intertwiner, a free restriction forces the entire
    readout to be free. Only a strict average gap is used. -/
theorem forced_space (h : 0<d) : candidateSpace hd=compatibleSpace d := by
  obtain ⟨T⟩ := ((system hd).nine_center χ skew (Signal.system_adj hd)
    (by decide) (by decide)).2.2
  obtain ⟨G,hG⟩ := adapted_exists hd
  exact forced (form G) _ _ (inclusion hd)
    (LinearMap.mulRight ℚ (residue hd T)) (extract hd T) (extracts hd T h) 16 (80/3)
    (by norm_num) (residue_bound hd T _ (form_invariant hd G hG))
    (fun M hm hz => prescribed hd T G M hm.1.1 hm.1.2 (zero_forces hd T _ hz))

end Gap
end
end KSFinal
