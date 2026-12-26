module

public import RankCompetition.NR01.TransferDistance
public import RankCompetition.NR01.TransferRotated
public import RankCompetition.NR01.TransferInteraction
public import RankCompetition.NR01.TransferSymmetric

/-! A sufficient condition for the original rank bound using
different linear representatives of the mass functional. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon Quadratic

variable {n r : ℕ} [NeZero n] {p : Pair n r} {x : LiftVertices p}

lemma rotated_distance (hx : deficit p x = 0)
    {y z : LiftVertices p} {i j : Fin n} (hy : p.project y.val = root i)
    (hz : p.project z.val = root j) :
    distance n i j = coordA p x y + coordA p x z -
      coordA p x y * coordA p x z - coordB p x y * coordB p x z := by
  have he : distance n i j = 1 - ((p.project y.val).re * (p.project z.val).re +
      (p.project y.val).im * (p.project z.val).im) := by
    rw [hy,hz,distance,Matrix.of_apply,root_re,root_re,root_im,root_im,cos_sub]
  rw [he,coordA_eq,coordA_eq,coordB_eq,coordB_eq]
  unfold deficit at hx
  symm
  linear_combination (((p.project y.val).re - (p.project x.val).re) *
      ((p.project z.val).re - (p.project x.val).re) +
      ((p.project y.val).im - (p.project x.val).im) *
      ((p.project z.val).im - (p.project x.val).im) - 1) * hx

theorem lower_polar (hn : 3 ≤ n) (hx : deficit p x = 0)
    (a b : Fin r → ℝ) (c : Fin r → Fin r → ℝ)
    (ha : ∀ z : LiftVertices p, ∑ i, a i * z.val i = coordA p x z)
    (hb : ∀ z : LiftVertices p, ∑ i, b i * z.val i = coordB p x z)
    (hc : ∀ z : LiftVertices p, ∀ i, ∑ j, c i j * z.val j = 1)
    (hq : ∀ i j, 0 ≤ interaction a b c i j) :
    prediction n ≤ r := by
  obtain ⟨e,he⟩ := p.representatives hn
  have ht : SymmetricFactors (distance n) r := by
    refine ⟨fun i => (e i).val, interaction a b c,fun i => (e i).property.1.2,
      interaction_symm a b c,hq,?_⟩
    intro i j
    have hu : relates a c (e i).val (e j).val := fun k _ _ => hc _ k
    have hv : relates a c (e j).val (e i).val := fun k _ _ => hc _ k
    have hh := cross_sum a b c _ _ hu hv
    rw [ha,ha,hb,hb] at hh
    rw [rotated_distance hx (he i) (he j),← hh]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  obtain ⟨B,M,hB,hS,hM,hD⟩ := ht.matrices
  exact lower_distance hn hB hS hM hD

end RankCompetition.NR01.Transfer
