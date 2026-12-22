module

public import StructureCompetition.PencilSelection.PathTests

/-!
# The strict head tests and the nonzero prefix residue are dense in the chart

PAIR-OBSTRUCTION.md §§5–6. The endpoint at parameter one is the
explicit genuine example. Only the family of true marked pairs is
used for this density statement. No existence result for arbitrary
prescribed degree-forty-four targets is assumed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P Q : Prefix} {F G : ℝ[X]}

theorem line_residue (P Q : Prefix) : ArcScalar (fun t => (prefixLine P Q t).h) := by
  have two := along_const 2
  have hd := along_blend P.d Q.d
  have he := along_blend P.e Q.e
  have hu := (along_blend P.h6 Q.h6).sub (two.mul hd)
  have hv := (along_blend P.h5 Q.h5).sub (two.mul he)
  exact (((along_blend P.h3 Q.h3).sub ((two.mul hd).mul he)).sub (hu.mul he)).sub (hv.mul hd)

theorem ExactMarks.strip (h : ExactMarks P F G) : InRows (upper (packed F G)) (lower (packed F G)) := by
  have hs := h.standard
  rw [upper_packed (hs.deg1.trans_le (by decide)),lower_packed (hs.deg2.trans_le (by decide))]
  rw [InRows,eraseHead,coeff_eq_zero_of_natDegree_lt (hs.deg2.trans_lt (by decide : 20 < 24)),
    map_zero,zero_mul,sub_zero]
  exact ⟨hs.deg1.le,hs.deg2.le⟩

theorem ExactMarks.guards (h : ExactMarks P F G)
    (hu : Usable (upper (packed F G)) (lower (packed F G))) : PairGuards F G := by
  have he := hu.2 h.strip
  have hs := h.standard
  have hf : monicAt 24 F = F := by rw [monicAt,hs.topF,inv_one,map_one,one_mul]
  have hg : monicAt 20 G = G := by rw [monicAt,hs.topG,inv_one,map_one,one_mul]
  have hz : trialShift F = 0 := by
    rw [trialShift,hf,centerShift,square_centered h.first,neg_zero,zero_div]
  rw [upper_packed (hs.deg1.trans_le (by decide)),lower_packed (hs.deg2.trans_le (by decide)),
    trialFirst,trialSecond,hz,taylor_zero,taylor_zero,eraseHead,
    coeff_eq_zero_of_natDegree_lt (hs.deg2.trans_lt (by decide : 20 < 24)),
    map_zero,zero_mul,sub_zero,hf,hg] at he
  exact he

theorem guarded_chart_path (hs : StandardPair F G) (hm : separated P F G 0) :
    ∃ f g : ℝ → ℝ[X], PathRows f ∧ PathRows g ∧ f 0 = F ∧ g 0 = G ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ExactMarks (prefixLine P genuinePrefix t) (f t) (g t) ∧
        (prefixLine P genuinePrefix t).h ≠ 0 ∧ PairGuards (f t) (g t) := by
  obtain ⟨f,g,hf,hg,hf₀,hg₀,hf₁,hg₁,he⟩ := chart_path hs hm
  have ht : packed (f 1) (g 1) = packed genuineRaw.f genuineRaw.g := by
    rw [hf₁,hg₁]
    simp [genuineRaw,RawPencil.f,RawPencil.g]
  have hz : (prefixLine P genuinePrefix 1).h ≠ 0 := by
    rw [prefixLine_right,genuine_feasible.1]; exact one_ne_zero
  refine ⟨f,g,hf,hg,hf₀,hg₀,?_⟩
  filter_upwards [he,genuineRaw.guarded.path hf hg ht,
      (line_residue P genuinePrefix).rat.nonzero hz] with t hm hu hn
  exact ⟨hm,hn,hm.guards (hu hm.strip)⟩

end
end StructureCompetition.PencilSelection
