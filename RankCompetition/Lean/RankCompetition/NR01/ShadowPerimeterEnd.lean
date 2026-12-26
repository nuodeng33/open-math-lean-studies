module

public import RankCompetition.NR01.ShadowPerimeterTrace

/-!
# The two boundary comparisons for a locally regular interval
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

open Real
variable {U : Finset (Fin r)} {e f : Fin n}

structure Clean (U : Finset (Fin r)) (e : Fin n) : Prop where
  size : U.card = d+1
  first : e ∈ F.block U
  second : e+1 ∈ F.block U
  row : F.dual.regular e
  left : F.ready e
  right : F.ready (e+1)

theorem terminal (hu : U.card = d+1) (hx : x ∈ F.block U) (hy : y ∉ F.block U)
    (ha : F.dual.regular a) (hry : F.regular y)
    (hax : incidentAt a x) (hay : incidentAt a y) :
    ∃ t, F.Fixed U t ∧ F.Push U t x y ∧ F.B a ⊆ U.erase t := by
  have hsub := F.contact.mpr hax
  obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card
    (show (F.B a).card < (F.A x).card by rw [F.in_block hx]; have := F.B_size ha; omega)
  have htu := F.from_block hx ht
  have hA : insert t (F.B a) = F.A x := eq_of_subset_of_card_le
    (insert_subset ht hsub) (by rw [card_insert_of_notMem ht',F.B_size ha,F.in_block hx])
  have hty : t ∉ F.A y := by
    intro e
    have he := insert_subset e (F.contact.mpr hay)
    rw [hA] at he
    have he' := eq_of_subset_of_card_le he (by rw [F.in_block hx,show (F.A y).card = d from hry])
    exact hy ((F.A_inj he') ▸ hx)

  have hba : F.B a ⊆ U.erase t := fun _ h => mem_erase.mpr
    ⟨fun e => ht' (e ▸ h),F.from_block hx (hsub h)⟩
  have hf (i : Fin n) : ¬ U.erase t ⊆ F.A i := by
    intro hi
    have hia := F.contact.mp (hba.trans hi)
    have hne : i ≠ x := by
      rintro rfl
      have he := eq_of_subset_of_card_le hi (by
        have := card_erase_add_one htu
        rw [F.in_block hx]
        omega)
      exact notMem_erase _ _ (he.symm ▸ ht)
    have hne' : x ≠ y := fun e => hy (e ▸ hx)
    have hne'' : i ≠ y := by
      rintro rfl
      have he := eq_of_subset_of_card_le hi (by
        have := card_erase_add_one htu
        rw [show (F.A i).card = d from hry]
        omega)
      exact hy (F.mem_block.mpr ⟨hry,by rw [← he];exact erase_subset _ _⟩)
    rcases hia with hia|hia <;> rcases hax with hax|hax <;>
      rcases hay with hay|hay
    · exact hne (hia.trans hax.symm)
    · exact hne (hia.trans hax.symm)
    · exact hne'' (hia.trans hay.symm)
    · exact hne' (hax.trans hay.symm)
    · exact hne' (hax.trans hay.symm)
    · exact hne'' (hia.trans hay.symm)
    · exact hne (hia.trans hax.symm)
    · exact hne (hia.trans hax.symm)
  refine ⟨t,⟨hu,htu,hf⟩,⟨hx,hty,?_⟩,hba⟩
  rw [← hA,erase_insert ht']
  exact F.contact.mpr hay

theorem clean_step (h : F.Clean U e) (hx : x ∈ F.block U) (hy : y ∉ F.block U)
    (ha : F.dual.regular a) (hry : F.regular y)
    (hax : incidentAt a x) (hay : incidentAt a y) (hf : F.B f ⊆ U) :
    slack n f x ≤ slack n f y := by
  obtain ⟨t,g,hp,_⟩ := F.terminal h.size hx hy ha hry hax hay
  obtain ⟨c,_,hsc⟩ := F.push_scales g hp
  have hlow := F.trace_fixed h.first h.second h.left h.right h.row g
  have h1 := F.from_block h.first
  have h2 := F.from_block h.second
  have h3 : F.B (e-1) ⊆ F.A e := by simpa using F.B_right (e-1)
  let K := 2*cos (theta n)*(1-cos (2*theta n))
  have hk (v : Fin n) :
      slack n (e-1) v + slack n (e+1) v - 2*cos (2*theta n)*slack n e v = K := by
    have h' := trace_slack (e-1) v
    rw [sub_add_cancel] at h'
    exact h'
  have he : K = c*K + F.massRow e t * F.H y t := by
    have hv := hk y
    rw [F.transfer_slack g hp hsc (h3.trans h1),
      F.transfer_slack g hp hsc ((F.B_left _).trans h2),
      F.transfer_slack g hp hsc ((F.B_left _).trans h1)] at hv
    rw [massRow]
    linear_combination -hv + c * hk x
  have hle : 1 ≤ c := by
    apply le_of_mul_le_mul_right _ (show 0 < K from trace_pos F.size)
    rw [one_mul]
    linarith [mul_nonpos_of_nonpos_of_nonneg hlow (F.nonneg y t)]
  rw [F.transfer_slack g hp hsc hf]
  exact (le_mul_of_one_le_left ((upper n F.size).nonneg _ _) hle).trans
    (le_add_of_nonneg_right (mul_nonneg (F.row_nonneg _ _) (F.nonneg _ _)))

end Perimeter

end RankCompetition.NR01.Odd.Cubic
