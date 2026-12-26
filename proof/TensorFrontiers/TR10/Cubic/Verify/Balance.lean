module

public import TensorFrontiers.TR10.Cubic.Verify.Sides
public import TensorFrontiers.TR10.Cubic.Normalize.Orientation

/-! Opposite orientations cancel the distinct-index cubic entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Verify

open Normalize
open Upper.Check (θ)

variable {n m : ℕ} {F : Fin m → Fin 4 → Fin n}
  {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

variable {S : Sides m}

theorem inverse_on_support (hc : Upper.Circuits θ F p c) (t : Fin m) :
    c t * (∏ i ∈ supp (p t), p t i) = 1 := by
  have h : supp (p t) = univ.image (F t) := by
    ext i
    simp [present hc]
  rw [h, prod_image (hc.distinct t).injOn]
  exact hc.inverse t

theorem on_flag (hc : Upper.Circuits θ F p c) (x : Flag m) :
    c x.1 * (∏ j ∈ cut F x, p x.1 j) = (minor F x : ℂ)⁻¹ := by
  rw [minor_cast hc]
  apply eq_inv_of_mul_eq_one_left
  rw [mul_assoc,cut_supp hc,prod_erase_mul _ _ (in_supp.mpr (hc.incidence _ _))]
  exact inverse_on_support hc _

theorem balanced_set (hc : Upper.Circuits θ F p c) (h : ∀ i, paired F S i)
    (K : Finset (Fin n)) (hk : K.card=3) :
    (∑ t, c t * (∏ j ∈ K, p t j)) = 0 := by
  have hz (t : Fin m) (ht : ¬ K ⊆ supp (p t)) : c t * (∏ j ∈ K, p t j) = 0 := by
    obtain ⟨j,hj,hz'⟩ := Finset.not_subset.mp ht
    rw [Finset.prod_eq_zero hj (not_not.mp (fun hh => hz' (in_supp.mpr hh))), mul_zero]
  by_cases hs : ∃ t, K ⊆ supp (p t)
  · obtain ⟨i,he⟩ := indices hc h hk hs
    have eh := (sides_spec h i).2.1.symm.trans he
    rw [← Finset.sum_subset (filter_subset (fun t => K ⊆ supp (p t)) univ)
      (fun t ht hn => hz t (fun he' => hn (mem_filter.mpr ⟨ht,he'⟩))),
      side_set hc h i he, Finset.sum_pair (sides_spec h i).1]
    have ha := on_flag hc (S i false)
    have hb := on_flag hc (S i true)
    rw [he] at ha
    rw [eh] at hb
    rw [ha,hb,(sides_spec h i).2.2,Int.cast_neg,inv_neg,neg_add_cancel]
  apply Finset.sum_eq_zero
  exact fun t _ => hz t (fun he => hs ⟨t,he⟩)

theorem balanced (hc : Upper.Circuits θ F p c) (h : ∀ i, paired F S i) :
    Balanced p c := by
  intro i j k hij hjk hik
  have he : ({i,j,k} : Finset (Fin n)).card = 3 := by
    simp [hij,hik,hjk]
  simpa [cubes,tri, hij,hik,hjk,mul_assoc] using balanced_set hc h _ he

end TensorFrontiers.TR10.Cubic.Verify
