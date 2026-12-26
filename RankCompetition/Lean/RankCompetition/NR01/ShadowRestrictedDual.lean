module

public import RankCompetition.NR01.ShadowRegion

/-!
# The opposite selected rows and their shifts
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

variable {U V : Finset (Fin r)} {p : Fin r}

def dual : Restricted n r (r+1-d) where
  size := F.size
  dim := by have := F.pos;omega
  pos := by have := F.dim;omega
  H := F.U
  U := fun i => F.H (i+1)
  nonneg := F.row_nonneg
  row_nonneg := fun i => F.nonneg _
  prod := by
    intro i j
    rw [← slack_swap j i,← F.prod]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  X := F.Y
  Y := F.X.image (· - 1)
  cols := F.rows
  rows := by
    rw [show r+1-(r+1-d) = d by have := F.dim;omega]
    refine ⟨fun i => F.cols.1 _,?_⟩
    intro i hi s hs
    have hne : i+1 ∉ F.X := fun e => hi (mem_image.mpr ⟨_,e,add_sub_cancel_right _ _⟩)
    obtain ⟨j,hj⟩ := F.cols.2 _ hne _ hs
    exact ⟨j-1,by simpa only [sub_add_cancel] using hj⟩

theorem dual_good (h : F.Good (i+1)) : F.dual.dual.Good i := by
  intro a hlo hhi
  rw [show r+1-(r+1-d) = d by have := F.dim;omega] at hhi
  have he := h (a+1) (by rw [add_sub_add_right_eq_sub];exact hlo)
    (by rw [add_sub_add_right_eq_sub];exact hhi)
  constructor
  · intro e
    obtain ⟨j,hj,hj'⟩ := mem_image.mp e
    have hja : j = a+1 := by rw [← hj',sub_add_cancel]
    exact he.1 (hja ▸ hj)
  intro e
  obtain ⟨j,hj,hj'⟩ := mem_image.mp e
  have hja : j = a+1+1+1 := by rw [← hj',sub_add_cancel]
  exact he.2 (hja ▸ hj)

def Center (U : Finset (Fin r)) (i : Fin n) :=
  U.card = d+1 ∧ i-1 ∈ F.block U ∧ i ∈ F.block U ∧ i+1 ∈ F.block U

def Turn (i : Fin n) := ∃ U, F.Center U i

theorem double_turn (h : F.dual.dual.Turn i) : F.Turn (i+1) := by
  obtain ⟨U,hu,hp,hi,hn⟩ := h
  rw [show r+1-(r+1-d) = d by have := F.dim;omega] at hu
  rw [F.dual.dual.mem_block] at hp hi hn
  change F.A (i-1+1) ⊆ U at hp
  rw [sub_add_cancel] at hp
  exact ⟨U,hu,by rw [add_sub_cancel_right]; exact F.mem_block.mpr hp,
    F.mem_block.mpr hi,F.mem_block.mpr hn⟩

theorem duoff (i : Fin n) : F.dual.A i = (F.B i)ᶜ := by
  rw [B,compl_compl]
  rfl

theorem common : p ∈ F.B i ↔ p ∈ F.A i ∧ p ∈ F.A (i+1) := by
  constructor
  · exact fun h => ⟨F.B_left _ h,F.B_right _ h⟩
  intro hp
  by_contra hn
  have hcard : (insert p (F.B i)).card = d := by rw [card_insert_of_notMem hn,F.B_size]
  have h1 : insert p (F.B i) = F.A i := eq_of_subset_of_card_le
    (insert_subset hp.1 (F.B_left i)) (by rw [hcard,F.cols.1])
  have h2 : insert p (F.B i) = F.A (i+1) := eq_of_subset_of_card_le
    (insert_subset hp.2 (F.B_right i)) (by rw [hcard,F.cols.1])
  exact (cyclic_step F.size i).1 (F.A_inj (h1.symm.trans h2))

omit [NeZero n] in
theorem entry (hx : x ∈ F.block (insert p (F.A i))) (hne : x ≠ i) : p ∈ F.A x := by
  by_contra hn
  have hsub : F.A x ⊆ F.A i :=
    fun _ h => (mem_insert.mp (F.mem_block.mp hx h)).resolve_left (fun e => hn (e ▸ h))
  exact hne (F.A_inj (eq_of_subset_of_card_le hsub (by rw [F.cols.1,F.cols.1])))

omit [NeZero n] in
theorem pairs_equal (hu : U.card = d+1) (hv : V.card = d+1)
    (hx : x ∈ F.block U) (hx' : x ∈ F.block V)
    (hy : y ∈ F.block U) (hy' : y ∈ F.block V) (hne : y ≠ x) : U = V := by
  obtain ⟨p,hpu,_,he⟩ := F.missing hu hx
  have hU : insert p (F.A x) = U := by rw [he,insert_erase hpu]
  have hpy : p ∈ F.A y := F.entry (by rw [hU];exact hy) hne
  have hsub := insert_subset (F.mem_block.mp hy' hpy) (F.mem_block.mp hx')
  rw [hU] at hsub
  exact eq_of_subset_of_card_le hsub (by rw [hu,hv])

end Restricted

end RankCompetition.NR01.Odd.Cubic
