module

public import StructureCompetition.PencilSelection.AnalyticEntry

/-!
# A jointly analytic branch at each simple finite root

PENCIL-SELECTION.md §3. The two independent parameters are the
shift and the first unshifted position, in that order.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {u : Z}
variable {D : Chart} {P : Prefix} {a τ : ℝ}

theorem analytic_scales {t x b : Z → ℝ}
    (ht : ContDiffAt ℝ ω t u) (hx : ContDiffAt ℝ ω x u) (hb : ContDiffAt ℝ ω b u)
    (hd : x u-t u ≠ 0) (hk : D.den P (t u) (x u) (b u) ≠ 0)
    (hp : (D.rev P (D.other P (x u) (b u))).p ≠ 0)
    (hw : wedge (D.fiber P (x u)).b (D.rev P (D.other P (x u) (b u))).b ≠ 0) :
    ContDiffAt ℝ ω (fun z => D.firstScale P (t z) (x z) (b z)) u ∧
    ContDiffAt ℝ ω (fun z => D.lastScale P (t z) (x z) (b z)) u ∧
    ContDiffAt ℝ ω (fun z => D.remaining P (t z) (x z) (b z)) u := by
  have h := analytic_fiber D P hx
  have hy : ContDiffAt ℝ ω (fun z => D.other P (x z) (b z)) u := h.p.mul hb
  have hk' : ContDiffAt ℝ ω (fun z => D.den P (t z) (x z) (b z)) u :=
    contDiffAt_const.sub (ht.mul hy)
  have hr := analytic_rev D P hy
  have hm : ContDiffAt ℝ ω (fun z => D.mass P (x z)) u := analytic_crossTerm h.b
  obtain ⟨hl,he⟩ := analytic_edge D P hy hp
  have hd' : ContDiffAt ℝ ω (fun _ : Z => P.displacement) u := contDiffAt_const
  have hs : ContDiffAt ℝ ω (fun z => D.rhs P (t z) (x z) (b z)) u :=
    ((h.p.smul (h.z.sub (h.w.smul hd'))).add (hm.smul hd')).add
      (((h.p.mul (hx.sub ht)).div hk' hk).smul hl)
  obtain ⟨hi,hj⟩ := analytic_coefs h.b hr.b hs hw
  have hv : ContDiffAt ℝ ω (fun z => D.lastScale P (t z) (x z) (b z)) u :=
    (hj.neg.mul hk').div (hx.sub ht) hd
  refine ⟨hi,hv,?_⟩
  exact (hk'.mul ((hm.sub (h.p.mul h.w)).sub (contDiffAt_const.mul (hi.pow 2)))).sub
    ((hx.sub ht).mul ((h.p.mul he).sub ((contDiffAt_const.mul hr.p).mul
      ((contDiffAt_const.mul hv).add (hb.mul (hv.pow 2))))))

theorem GoodRoot.branch (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0) :
    ∃ b : Pair → ℝ, b (τ,a) = D.endRoot P τ a ∧ ContDiffAt ℝ ω b (τ,a) ∧
      ∀ᶠ z in 𝓝 (τ,a), D.remaining P z.1 z.2 (b z) = 0 ∧ ContDiffAt ℝ ω b z := by
  let c := D.endRoot P τ a
  have hr : D.endSlope P τ a*c+D.j P a = 0 := by
    rw [show c = -(D.j P a)/D.endSlope P τ a from rfl,
      mul_div_cancel₀ _ (h.endSlope_ne hh hd),neg_add_cancel]
  apply analytic_crossing (f := fun z : Pair × ℝ => D.remaining P z.1.1 z.1.2 z.2)
    _ (h.endSlope_ne hh hd) (h.affine hd) hr
  have hk : D.den P τ a c ≠ 0 := by rw [h.den_one]; exact one_ne_zero
  have hp : (D.rev P (D.other P a c)).p ≠ 0 := by rw [h.other_zero,reverse_at_zero]; exact one_ne_zero
  have hw : wedge (D.fiber P a).b (D.rev P (D.other P a c)).b ≠ 0 := by
    rw [h.other_zero,reverse_at_zero]
    exact h.det
  exact (analytic_scales (u := ((τ,a),c)) contDiffAt_fst.fst contDiffAt_fst.snd
    contDiffAt_snd hd hk hp hw).2.2

end
end StructureCompetition.PencilSelection
