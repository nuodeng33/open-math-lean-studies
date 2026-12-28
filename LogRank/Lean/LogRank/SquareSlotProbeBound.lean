module

public import LogRank.SquareSlotRegular

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d : ℕ} {H P : Op Z d} {v : Key Z d → ℝ} {t s : ℝ}

/-- Simultaneously bounded output and preimage matrices. -/
structure Probe (v : Key Z d → ℝ) (s : ℝ) (H : Op Z d) : Prop where
  short : Moment.Contractive H
  factor : ∃ C, hankel v * C = H ∧ Cost C (s^2)

theorem Probe.empty (h : Probe v s H) (a : Key Z d) : H (Jet.empty Z d) a = 0 := by
  obtain ⟨C,rfl,-⟩ := h.factor
  simp [Matrix.mul_apply,hankel_empty]

theorem Probe.transfer (h : Probe v s H) (g : FilterStep (hankel v) t P) :
    Cost (Hᵀ-Hᵀ*Pᵀ) (t*s^2) := by
  rw [← transpose_mul, ← transpose_sub]
  apply Cost.transp _ (mul_nonneg g.pos.le (sq_nonneg _))
  intro x
  obtain ⟨C,rfl,hc⟩ := h.factor
  simp only [sub_mulVec, ← mulVec_mulVec]
  rw [mul_assoc]
  exact (g.res (C *ᵥ x)).trans (mul_le_mul_of_nonneg_left (hc x) g.pos.le)

theorem Probe.exchange (h : Probe v s H) (hv : central v) (x y : Key Z d → ℝ) :
    shared H *ᵥ Moment.tens x y = shared H *ᵥ Moment.tens y x := by
  obtain ⟨C,rfl,-⟩ := h.factor
  rw [shared_pair,shared_pair]
  funext i
  change (hankel v * C).col i ⬝ᵥ _ = (hankel v * C).col i ⬝ᵥ _
  exact (hv.hankel (C.col i)).swap _ _

theorem concat_cost (x y : Key Z d → ℝ) :
    en (concat x y) ≤ (d+1) * (en x * en y) := by
  rw [← en_pair]
  exact merge_cost Z d _

theorem Probe.shared_left (h : Probe v s H) (g : FilterStep (hankel v) t P)
    (x y : Key Z d → ℝ) :
    en (shared H *ᵥ Moment.tens x y - shared H *ᵥ Moment.tens (P *ᵥ x) y) ≤
      (d+1) * (t*s^2) * (en x * en y) := by
  obtain ⟨C,rfl,hc⟩ := h.factor
  have ht := g.pos
  apply en_dual _ (mul_nonneg (by positivity) (mul_nonneg (en_nn _) (en_nn _)))
  intro z
  rw [dotProduct_sub,shared_pair,shared_pair,adjoint,adjoint,transpose_transpose,
    ← mulVec_mulVec,hankel_product,hankel_product,dotProduct_comm (P *ᵥ x) _,
    adjoint P,g.symm,dotProduct_comm _ x,← dotProduct_sub]
  have hb := g.res (concat (clean y) (C *ᵥ z))
  apply (Angle.cs _ _).trans
  change en x * _ ≤ _
  have hl := (concat_cost (clean y) (C *ᵥ z)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (clean_bound y) (hc z) (en_nn _) (en_nn _))
      (by positivity))
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hl ht.le))
    (en_nn x)).trans_eq (by ring)

end LogRank.Square
