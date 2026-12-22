module

public import StructureCompetition.BinaryForms.ExtraDirection

/-! Combine the interlaced rows and the remaining directions in the exact angular derivative factorization. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

theorem cap_pos (hd : 0<d) (r : ℕ) : 0<productCap d r := by
  have hp := Nat.factorial_pos (r+1)
  unfold productCap
  positivity

theorem CriticalFrame.double_product (h : CriticalFrame d P b S) (hd : 0<d)
    (ξ : ℝ × ℝ → ℝ)
    (hx : ∀ u∈fullArcs d P b S, ξ u∈Ioo u.1 u.2) (hk : 2≤(fullArcs d P b S).card) :
    let A := fullArcs d P b S
    let r := d-A.card
    ∏ u∈A, ∏ t∈leftMarks b S, 2*|sin (ξ u-t)| ≤ productCap d r^r * 2^A.card := by
  classical
  let A := fullArcs d P b S
  let L := A.image Prod.fst
  let E := leftMarks b S \ L
  let r := d-A.card
  have hs : A⊆gaps (insert b S) := Finset.filter_subset _ _
  have hc : E.card=r := by
    rw [show E=_ from rfl,Finset.card_sdiff_of_subset h.left_subset,h.left_card,
      Finset.card_image_of_injOn (first_injective hs)]
  have he := Finset.prod_le_prod₀ (s := E) (f := fun t => ∏ u∈A, 2*|sin (ξ u-t)|)
    (g := fun _ => productCap d r) (fun t _ => Finset.prod_nonneg (fun _ _ => by positivity))
    (fun t _ => h.extra_product hd t ξ hx hk)
  rw [Finset.prod_const,hc] at he
  have hv : ∏ t∈L, ∏ u∈A, 2*|sin (ξ u-t)| ≤ 2^A.card := by
    rw [Finset.prod_comm]
    exact h.arc_interlace ξ hx
  have hr := mul_le_mul he hv
    (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity)))
    (pow_nonneg (cap_pos hd r).le _)
  unfold E L at hr
  rw [Finset.prod_sdiff h.left_subset,Finset.prod_comm] at hr
  exact hr

theorem CriticalFrame.aggregate (h : CriticalFrame d P b S) (hd : 0<d)
    (hk : 2≤(fullArcs d P b S).card) :
    let m := (fullArcs d P b S).card
    let r := d-m
    (2*m/π:ℝ)^m≤(d*topAmplitude d P)^m*productCap d r^r := by
  obtain ⟨ξ,hx,he⟩ := h.large_product (Finset.card_pos.mp (by omega))
  have hh := h.double_product hd ξ hx hk
  have hm : 0≤(d:ℝ)*topAmplitude d P/2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (top_nonneg _ _)) (by norm_num)
  simp only [h.left_product] at he
  rw [Finset.prod_mul_distrib,Finset.prod_const] at he
  have hv := he.trans (mul_le_mul_of_nonneg_left hh (pow_nonneg hm _))
  rw [mul_comm (productCap _ _ ^ _),←mul_assoc,←mul_pow,div_mul_cancel₀ _ (by norm_num)] at hv
  exact hv

end
end StructureCompetition.BinaryForms
