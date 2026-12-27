module

public import StructureCompetition.PencilSelection.MarkCoordinates

/-!
# Rational path from arbitrary positions to the certified feasible pair

PAIR-OBSTRUCTION.md §6. Interpolate the marked values before
restoring the factors. The second mark position follows the
twentieth-row difference. Thus the restored lower factor remains
monic wherever the difference is nonzero.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G : ℝ[X]} {a b : ℝ → ℝ[X]}

theorem gap_path (ha : PathRows a) (hb : PathRows b) :
    ArcScalar (fun t => markGap (a t) (b t)) := (hb.sub ha) 20

theorem mark_path_rows (ha : PathRows a) (hb : PathRows b) (s : ℝ)
    (h₀ : markGap (a 0) (b 0) ≠ 0) (h₁ : markGap (a 1) (b 1) ≠ 0) :
    PathRows (fun t => markFirst (a t) (b t) (blend s 0 t)) ∧
    PathRows (fun t => markSecond (a t) (b t)) := by
  have hg := (hb.sub ha).scale ((gap_path ha hb).inv h₀ h₁)
  exact ⟨ha.sub (hg.scale (along_blend s 0)),hg⟩

theorem chart_path (hs : StandardPair F G) (hm : separated P F G 0) :
    ∃ f g : ℝ → ℝ[X], PathRows f ∧ PathRows g ∧
      f 0 = F ∧ g 0 = G ∧ f 1 = genuineF ∧ g 1 = genuineG ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ExactMarks (prefixLine P genuinePrefix t) (f t) (g t) := by
  obtain ⟨s,r,hn,_,hu,hv⟩ := hm
  obtain ⟨a,ha,ha₀,ha₁,hpa⟩ :=
    MarkValue.line (show MarkValue P (F+C s*G) from hu) genuine_marks.1
  obtain ⟨b,hb,hb₀,hb₁,hpb⟩ :=
    MarkValue.line (show MarkValue P (F+C r*G) from hv) genuine_marks.2
  obtain ⟨he,hf,hg⟩ := mark_recovery hs hn
  obtain ⟨hk,hf',hg'⟩ := genuine_restore
  have h₀ : markGap (a 0) (b 0) ≠ 0 := by
    rw [ha₀,hb₀,he]
    exact sub_ne_zero.mpr hn.symm
  have h₁ : markGap (a 1) (b 1) ≠ 0 := by rw [ha₁,hb₁,hk]; norm_num
  obtain ⟨h₁',h₂'⟩ := mark_path_rows ha hb s h₀ h₁
  refine ⟨_,_,h₁',h₂',?_,?_,?_,?_,?_⟩
  · rw [ha₀,hb₀,blend_left,hf]
  · rw [ha₀,hb₀,hg]
  · rw [ha₁,hb₁,blend_right,hf']
  · rw [ha₁,hb₁,hg']
  filter_upwards [(gap_path ha hb).rat.nonzero h₁] with t ht
  exact (hpa t).restore (hpb t) ht _

end
end StructureCompetition.PencilSelection
