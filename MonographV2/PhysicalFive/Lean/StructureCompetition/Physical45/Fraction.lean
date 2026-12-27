module

public import StructureCompetition.Physical45.UnitDirections

/-! NIL-PHYSICAL-44. Transfer any neighborhood of a normalized cubic layer to a fixed fraction of every small ordinary ball. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter Set Metric MeasureTheory
open scoped Polynomial
noncomputable section

namespace Center
variable (y : Center)

def center45 : Coefficients := read45.symm (readLin y.origin)

lemma window_image (P : Coefficients) (r : ℝ) :
    make (read45 (y.center45 + r • P)) = y.raw (read45 P) r := by
  rw [center45,map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply]
  change buildLin (readLin y.origin + r • read45 P) = _
  rw [map_add,map_smul]
  change make (coordinates 45 y.origin) + r • make (read45 P) = _
  rw [make_inv (y.origin_top.1.trans_lt (by decide))]
  rfl

def reaches (z : Coefficients) (r B : ℝ) (s : Set (ℝ × Active)) :=
  ∃ P : Ambient, make (read45 z) = y.raw P r ∧ y.Valid P r B s

theorem positive_fraction {w : Cubic} (hw : w 9 = 4)
    {s : Set (ℝ × Active)} (hs : s ∈ 𝓝 (0,nil w)) :
    ∃ κ ρ B : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < B ∧
    ∀ r : ℝ, 0 < r → r < ρ →
      ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
        volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
        ∀ z ∈ U, y.reaches z r B s := by
  obtain ⟨d,δ,ρ,B,hd,hr,hb,sub,h⟩ := y.unit_ball hw hs
  refine ⟨δ^45,ρ,B,by positivity,hr,hb,?_⟩
  intro r pos lt
  refine ⟨ball (y.center45 + r • d) (r*δ),isOpen_ball,
    ⟨_,mem_ball_self (mul_pos pos hd)⟩,?_,volume_ratio _ _ hd,?_⟩
  · intro z hz
    obtain ⟨P,hP,rfl⟩ := transport _ _ _ pos hz
    exact contained _ _ pos (sub hP)
  intro z hz
  obtain ⟨P,hP,rfl⟩ := transport _ _ _ pos hz
  exact ⟨read45 P,y.window_image P r,h _ hP r (by rwa [abs_of_pos pos]) (by rwa [abs_of_pos pos])⟩

end Center

end
end StructureCompetition.Physical45
