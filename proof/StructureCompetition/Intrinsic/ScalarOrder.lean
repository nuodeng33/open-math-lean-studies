module

public import StructureCompetition.Intrinsic.Scalar

/-! Order, lattice operations and nonnegative integer powers on continuous semialgebraic functions. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Scalar

variable {f g : E → ℝ}

theorem max_value (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun x => max (f x) (g x)) := by
  refine hf.merge (q := max) hg (continuous_fst.max continuous_snd) ?_
  have ha : IsPoly (fun z : ℝ × ℝ × ℝ => z.2.1) := (PMap.fst.comp PMap.snd).scalar
  have hb : IsPoly (fun z : ℝ × ℝ × ℝ => z.2.2) := (PMap.snd.comp PMap.snd).scalar
  have ht : IsPoly (fun z : ℝ × ℝ × ℝ => z.1) := PMap.fst.scalar
  refine (((ha.le hb).and (ht.eq hb)).or ((hb.le ha).and (ht.eq ha))).congr ?_
  intro z
  constructor
  · rintro (⟨h,e⟩|⟨h,e⟩)
    · exact e.trans (max_eq_right h).symm
    exact e.trans (max_eq_left h).symm
  intro e
  exact (le_total z.2.1 z.2.2).imp
    (fun h => ⟨h,e.trans (max_eq_right h)⟩) (fun h => ⟨h,e.trans (max_eq_left h)⟩)

theorem min_value (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun x => min (f x) (g x)) := by
  have ht := (hf.add hg).sub (hf.max_value hg)
  have eq : (fun x => f x + g x - max (f x) (g x)) = (fun x => min (f x) (g x)) := by
    funext x
    exact sub_eq_iff_eq_add.mpr (min_add_max _ _).symm
  exact eq ▸ ht

theorem pow (hf : Scalar f) : ∀ k : ℕ, Scalar (fun x => f x ^ k)
  | 0 => by simp only [pow_zero];exact constant 1
  | k+1 => by simp only [pow_succ];exact (hf.pow k).mul hf

theorem le (hf : Scalar f) (hg : Scalar g) :
    Semi (fun x => f x ≤ g x) := by
  have h := (hg.sub hf).graph
  refine (h.and ((IsPoly.const 0).le PMap.snd.scalar)).exists_real.congr ?_
  intro x
  simp only [exists_eq_left,sub_nonneg]

end Scalar

end
end StructureCompetition.Intrinsic
