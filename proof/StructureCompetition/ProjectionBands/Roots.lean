module

public import StructureCompetition.ProjectionBands.Subdivide
public import StructureCompetition.ProjectionBands.Bounds

/-! Recursive global coverage of the real zero sets, with extra sections allowed. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Polynomial RealProjection SemiGeometry Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {p : Param E} {n : ℕ} {c : ℝ}

theorem Fixed.cover (h : Fixed p n c) (hc : c ≠ 0) :
    ∃ S : Finset (Slice E), ∀ x t, value (point x) t p = 0 → ∃ r ∈ S, r.val x = t := by
  induction n generalizing p c with
  | zero =>
    refine ⟨∅,fun x t ht => ?_⟩
    obtain ⟨hd,hl⟩ := h x
    rw [value,eq_C_of_natDegree_eq_zero hd,eval_C,← hd,coeff_natDegree,hl] at ht
    exact (hc ht).elim
  | succ n ih =>
    have hn : (n:ℝ) + 1 ≠ 0 := by positivity
    obtain ⟨D,hD⟩ := ih h.step (mul_ne_zero hc hn)
    let B := fun x => total p (n+1) x * |c|⁻¹ + 1
    have hb : IsPoly B := ((total_poly p (n+1)).mul (.const _)).add (.const _)
    let a := Slice.poly ((IsPoly.const 0).sub hb)
    let b := Slice.poly hb
    have hab (x : E) : a.val x ≤ b.val x := by
      have pos : 0 ≤ B x :=
        add_nonneg (mul_nonneg (total_nonneg ..) (inv_nonneg.mpr (abs_nonneg _))) zero_le_one
      exact (sub_le_self _ pos).trans pos
    obtain ⟨S,hS⟩ := subdivide p D a b hab fun x t _ => hD x t
    refine ⟨S,fun x t ht => hS x t ?_ ht⟩
    have hl : |t| < B x := h.enclosed hc x ht
    rw [abs_lt] at hl
    exact ⟨(zero_sub (B x)).le.trans hl.1.le,hl.2.le⟩

/-- The fixed degree and the leading constant refer to the actual univariate fibers. -/
def Uniform (f : E × ℝ → ℝ) :=
  ∃ (n : ℕ) (c : ℝ), c ≠ 0 ∧ ∀ x : E, ∃ q : ℝ[X],
    q.natDegree = n ∧ q.leadingCoeff = c ∧ ∀ t, q.eval t = f (x,t)

theorem cover_one {f : E × ℝ → ℝ} (hf : IsPoly f) (hu : Uniform f) :
    ∃ S : Finset (Slice E), ∀ x t, f (x,t) = 0 → ∃ r ∈ S, r.val x = t := by
  obtain ⟨p,hp⟩ := split_polynomial hf
  obtain ⟨n,c,hc,h⟩ := hu
  have fixed : Fixed p n c := by
    intro x
    obtain ⟨q,hd,hl,he⟩ := h x
    have eq : p.map (point x) = q := Polynomial.funext fun t => (hp x t).trans (he t).symm
    rw [eq]
    exact ⟨hd,hl⟩
  obtain ⟨S,hs⟩ := fixed.cover hc
  exact ⟨S,fun x t ht => hs x t ((hp x t).trans ht)⟩

end
end StructureCompetition.ProjectionBands
