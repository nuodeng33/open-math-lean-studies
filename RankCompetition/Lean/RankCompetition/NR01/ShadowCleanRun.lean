module

public import RankCompetition.NR01.ShadowTrace

/-!
# Bounds on a block containing a clean perimeter edge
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

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}

open Real
variable {U : Finset (Fin r)} {e f : Fin n}

structure Clean (U : Finset (Fin r)) (e : Fin n) : Prop where
  size : U.card = d+1
  first : e ∈ F.block U
  second : e+1 ∈ F.block U
  left : e ∉ F.X
  right : e+1 ∉ F.X

theorem terminal (hu : U.card = d+1) (hx : x ∈ F.block U) (hy : y ∉ F.block U)
    (hax : incidentAt a x) (hay : incidentAt a y) :
    ∃ t, F.Fixed U t ∧ F.Push U t x y ∧ F.B a ⊆ U.erase t := by
  have hsub := F.contact.mpr hax
  obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card
    (show (F.B a).card < (F.A x).card by rw [F.cols.1]; have := F.B_size a; omega)
  have htu := F.mem_block.mp hx ht
  have hA : insert t (F.B a) = F.A x := eq_of_subset_of_card_le
    (insert_subset ht hsub) (by rw [card_insert_of_notMem ht',F.B_size,F.cols.1])
  have hty : t ∉ F.A y := by
    intro e
    have he := insert_subset e (F.contact.mpr hay)
    rw [hA] at he
    have he' := eq_of_subset_of_card_le he (by rw [F.cols.1,F.cols.1])
    exact hy ((F.A_inj he') ▸ hx)
  have hf (i : Fin n) (hi : i ∈ F.block U) : t ∈ F.A i := by
    by_contra hn
    have hei : F.A i = U.erase t := by
      refine eq_of_subset_of_card_le (fun _ h =>
        mem_erase.mpr ⟨fun e => hn (e ▸ h),F.mem_block.mp hi h⟩) ?_
      have := card_erase_add_one htu
      rw [F.cols.1]
      omega
    have hia : incidentAt a i := F.contact.mp (by
      rw [hei]
      exact fun _ h => mem_erase.mpr ⟨fun e => ht' (e ▸ h),F.mem_block.mp hx (hsub h)⟩)
    have hne : i ≠ x := fun e => hn (e.symm ▸ ht)
    have hne' : x ≠ y := fun e => hy (e ▸ hx)
    have hne'' : i ≠ y := fun e => hy (e ▸ hi)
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
  refine ⟨t,⟨hu,hf⟩,⟨hx,hty,?_⟩,?_⟩
  · rw [← hA,erase_insert ht']
    exact F.contact.mpr hay
  exact fun _ h => mem_erase.mpr ⟨fun e => ht' (e ▸ h),F.mem_block.mp hx (hsub h)⟩

theorem clean_step (h : F.Clean U e) (hx : x ∈ F.block U) (hy : y ∉ F.block U)
    (hax : incidentAt a x) (hay : incidentAt a y) (hf : F.B f ⊆ U) :
    slack n f x ≤ slack n f y := by
  obtain ⟨t,g,hp,_⟩ := F.terminal h.size hx hy hax hay
  obtain ⟨c,_,hsc⟩ := F.push_scales g hp
  have hlow := F.trace_fixed h.first h.second h.left h.right g
  have h1 := F.mem_block.mp h.first
  have h2 := F.mem_block.mp h.second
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

theorem limit (h : F.Clean U e) (hs : Stretch (F.block U) a b) (hf : F.B f ⊆ U) :
    (f-a).val ≤ (b-a).val :=
  interval_rows F.size ((by decide : 0 < 2).trans_le hs.len)
    (F.clean_step h (hs.ends F.size).1 hs.before (Or.inr rfl) (Or.inl rfl) hf)
    (F.clean_step h (hs.ends F.size).2.2.1 hs.after (Or.inl rfl) (Or.inr rfl) hf)

theorem inside (h : F.Clean U e) (hs : Stretch (F.block U) a b) (hi : i ∈ F.block U) :
    0 < (i-a).val ∧ (i-a).val ≤ (b-a).val :=
  ⟨Joint.past_start (fun h => hs.before (h ▸ hi)),
    F.limit h hs ((F.B_left _).trans (F.mem_block.mp hi))⟩

theorem long (h : F.Clean U e) (hs : Stretch (F.block U) a b) (hw : F.Wide) :
    4 ≤ (b-a).val := by
  have hsub : (F.block U).image (fun i => (i-a).val-1) ⊆ range (b-a).val := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have := F.inside h hs hi
    exact mem_range.mpr (by omega)
  have hi : Set.InjOn (fun i => (i-a).val-1) (↑(F.block U) : Set (Fin n)) := by
    intro i hx j hy ht
    have := F.inside h hs hx
    have := F.inside h hs hy
    change (i-a).val-1 = (j-a).val-1 at ht
    exact sub_left_inj.mp (Fin.ext (by omega : (i-a).val = (j-a).val))
  have hle := card_le_card hsub
  rw [card_range,card_image_of_injOn hi] at hle
  exact (F.four_points hw h.size h.first h.second h.left h.right).trans hle

end Restricted

end RankCompetition.NR01.Odd.Cubic
