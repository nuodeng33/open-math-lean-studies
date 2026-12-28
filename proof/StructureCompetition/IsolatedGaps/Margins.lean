module

public import StructureCompetition.IsolatedGaps.Rows

/-! Polynomial dependence of the normal prefix, both projections and both sign tests. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {Y : E → ℝ[X]} {z g c : E → ℝ}

lemma rows_strip {P : E → Prefix} (l : Level) (hh : Rows (fun x => (P x).H))
    (hl : Rows (fun x => (P x).L)) (hy : Rows Y) : Rows (fun x => strip (P x) l (Y x)) := by
  have ht : Rows (fun x => (P x).T) := hh.mul hl
  have h₂ : Rows (fun x => twenty (P x)) := ht.mul hh
  have h₃ : Rows (fun x => square (P x)) := ht.mul ht
  have h₄ : Rows (fun x => fortyFour (P x)) := h₃.mul h₂
  have common {p : E → ℝ[X]} (hp : Rows p) :
      Rows (fun x => clearV (P x) (trim 20 (twenty (P x)) (p x))) :=
    (hh.trimmed 8 (ht.trimmed 12 (h₂.trimmed 20 hp))).early
  cases l
  · exact common hy
  · exact common (h₃.trimmed 24 hy)
  exact common (h₃.trimmed 24 (h₄.trimmed 44 hy))

theorem prefix_rows (l : Level) (a : ℝ) (hz : IsPoly z) (hg : IsPoly g) :
    Rows (fun x => (normal l (z x) (g x) a).H) ∧ Rows (fun x => (normal l (z x) (g x) a).L) := by
  have hu : IsPoly (fun x => slopeU l (z x) a) :=
    ((IsPoly.const _).mul hz).add ((IsPoly.const _).mul ((hz.pow 2).add (.const _)))
  have hd : IsPoly (fun x => slopeD l (z x) a) :=
    ((IsPoly.const _).mul hz).sub ((IsPoly.const _).mul ((hz.pow 2).add (.const _)))
  have hw : IsPoly (fun x => (normal l (z x) (g x) a).h3) := by
    simp only [normal,div_eq_mul_inv]
    exact hu.add (((hg.sub hz).sub ((IsPoly.const _).mul hd)).mul (.const _))
  exact ⟨(Rows.fixed (X^8)).add (((((((Rows.fixed (X^6)).scale hu).add
    (Rows.fixed (C 1 * X^5))).add (Rows.fixed (C 0 * X^4))).add
    ((Rows.fixed (X^3)).scale hw)).add (Rows.fixed (C 0 * X^2))).add (Rows.fixed (C 0 * X))),
    (Rows.fixed (X^4)).add (((Rows.fixed (X^2)).scale hd).add (Rows.fixed (C (-1) * X)))⟩

theorem residual_rows (l : Level) (σ : Side) (hy : Rows Y) (hz : IsPoly z) (hg : IsPoly g) :
    Rows (fun x => residual l σ (Y x) (z x) (g x)) := by
  obtain ⟨hh,hl⟩ := prefix_rows l σ.code hz hg
  exact rows_strip (P := fun x => normal l (z x) (g x) σ.code) l hh hl
    (hy.sub (.head l hz (.const 1)))

def margin (l : Level) (σ : Side) (c : ℝ) (Y : ℝ[X]) (z g : ℝ) :=
  threshold σ z - radius l σ c (residual l σ Y z g)

theorem margin_poly (l : Level) (σ : Side) (hc : IsPoly c)
    (hy : Rows Y) (hz : IsPoly z) (hg : IsPoly g) :
    IsPoly (fun x => margin l σ (c x) (Y x) (z x) (g x)) :=
  ((IsPoly.const 1).sub ((IsPoly.const σ.sign).mul (hz.sub (.const 3)))).sub
    (Rows.radius_poly l σ hc (residual_rows l σ hy hz hg))

theorem semi_miss {l : Level} (hy : Rows Y) (hz : IsPoly z) (hg : IsPoly g)
    (hc : IsPoly c) (hh : ∀ x, Head l (Y x) (z x) 1 (g x)) :
    Semi (fun x => ¬ InImage l (c x) (Y x)) := by
  apply ((margin_poly l .plus hc hy hz hg).positive.and
    (margin_poly l .minus hc hy hz hg).positive).congr
  intro x
  simp only [margin,sub_pos,image_test (hh x),Miss,hit_iff (hh x),not_le]

end

end StructureCompetition.IsolatedGaps
