module

public import RankCompetition.NR01.ShadowOneTen

/-!
# Lifts with possibly singular vertices away from a given interval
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

structure Perimeter (n r d : ℕ) where
  size : 3 ≤ n
  dim : d ≤ r
  pos : 1 ≤ d
  H : Fin n → Fin r → ℝ
  U : Fin n → Fin r → ℝ
  nonneg : ∀ i s, 0 ≤ H i s
  row_nonneg : ∀ a s, 0 ≤ U a s
  prod : ∀ a i, ∑ s, U a s * H i s = slack n a i

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

abbrev A (i : Fin n) := active (F.H i)

def B (a : Fin n) := (active (F.U a))ᶜ

omit [NeZero n] in
theorem mem_B : s ∈ F.B a ↔ F.U a s ≠ 0 := by rw [B,mem_compl,mem_active]


def regular (i : Fin n) := (F.A i).card = d
def ready (i : Fin n) := F.regular i ∧
  ∀ s ∈ F.A i, ∃ j, s ∉ F.A j ∧ (F.A i).erase s ⊆ F.A j

omit [NeZero n] in
theorem A_inj : Function.Injective F.A := by
  intro i j e
  by_contra ne
  obtain ⟨a,ha,hj⟩ := sepRow F.size ne
  rw [← F.prod] at hj ha
  apply ha.ne'
  apply sum_eq_zero
  intro s _
  by_cases h : F.H i s = 0
  · exact mul_eq_zero_of_right _ h
  have h' : F.H j s ≠ 0 := fun h' => h
    (mem_active.mp (show s ∈ F.A i by rw [e]; exact mem_active.mpr h'))
  exact mul_eq_zero_of_left ((mul_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (F.row_nonneg a t)
      (F.nonneg j t))).mp hj s (mem_univ _))).resolve_right h') _

theorem contact : F.B a ⊆ F.A i ↔ incidentAt a i := by
  rw [← zero_at F.size,← F.prod]
  constructor
  · intro h
    apply sum_eq_zero
    intro s _
    by_cases hs : F.U a s = 0
    · exact mul_eq_zero_of_left hs _
    exact mul_eq_zero_of_right _ (mem_active.mp (h (F.mem_B.mpr hs)))
  intro h s hs
  apply mem_active.mpr
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun t _ =>
    mul_nonneg (F.row_nonneg a t) (F.nonneg i t))).mp h s (mem_univ _))).resolve_left (F.mem_B.mp hs)

theorem B_left (a : Fin n) : F.B a ⊆ F.A a := F.contact.mpr (Or.inl rfl)

theorem B_right (a : Fin n) : F.B a ⊆ F.A (a+1) := F.contact.mpr (Or.inr rfl)

theorem B_inj : Function.Injective F.B := by
  intro a b h
  by_contra ne
  have h1 : F.B a ⊆ F.A b := h.symm ▸ F.B_left b
  have h2 : F.B b ⊆ F.A a := h ▸ F.B_left a
  have e := (F.contact.mp h1).resolve_left (Ne.symm ne)
  have e' := (F.contact.mp h2).resolve_left ne
  exact (cyclic_step F.size a).2 (e'.trans (congrArg (· + 1) e))


def dual : Perimeter n r (r+1-d) where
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

theorem B_size (ha : F.dual.regular a) : (F.B a).card + 1 = d := by
  change (active (F.U a)).card = _ at ha
  rw [B,card_compl,ha,Fintype.card_fin]
  have := F.pos
  have := F.dim
  omega

theorem counterpart (ha : F.dual.ready a) (hs : s ∉ F.B a) :
    ∃ b, b ≠ a ∧ F.B b ⊆ insert s (F.B a) := by
  have h : s ∈ active (F.U a) := by simpa only [B,mem_compl,not_not] using hs
  obtain ⟨b,hb,hb'⟩ := ha.2 s h
  refine ⟨b,fun e => hb (e.symm ▸ h),?_⟩
  intro t ht
  by_cases e : t = s
  · exact mem_insert.mpr (Or.inl e)
  exact mem_insert_of_mem (mem_compl.mpr (fun h' => mem_compl.mp ht
    (hb' (mem_erase.mpr ⟨e,h'⟩))))

variable {U : Finset (Fin r)}

def block (U : Finset (Fin r)) := univ.filter fun i => F.regular i ∧ F.A i ⊆ U

omit [NeZero n] in
theorem mem_block : i ∈ F.block U ↔ F.regular i ∧ F.A i ⊆ U := by simp [block]

omit [NeZero n] in
theorem from_block (hi : i ∈ F.block U) : F.A i ⊆ U := (F.mem_block.mp hi).2

omit [NeZero n] in
theorem in_block (hi : i ∈ F.block U) : (F.A i).card = d := (F.mem_block.mp hi).1

omit [NeZero n] in
theorem card_block (hu : U.card = d+1) : (F.block U).card ≤ d+1 := by
  have hh (x : Fin n) (h : x ∈ F.block U) : ∃ s ∈ U, U.erase s = F.A x := by
    have hs := F.from_block h
    obtain ⟨s,he⟩ := card_eq_one.mp
      (show (U \ F.A x).card = 1 by rw [card_sdiff_of_subset hs,hu,F.in_block h];omega)
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (show s ∈ U \ F.A x by rw [he]; simp)
    refine ⟨s,h1,?_⟩
    symm
    refine eq_of_subset_of_card_le (fun _ hr => mem_erase.mpr ⟨fun e => h2 (e ▸ hr),hs hr⟩) ?_
    have := card_erase_add_one h1
    rw [F.in_block h]
    omega
  have hs : (F.block U).image F.A ⊆ U.image U.erase := by
    intro T h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr (hh i hi)
  have hle := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective _ F.A_inj,hu] at hle
  exact hle

omit [NeZero n] in
theorem missing (hu : U.card = d+1) (hi : i ∈ F.block U) :
    ∃ s ∈ U, s ∉ F.A i ∧ F.A i = U.erase s := by
  have hs := F.from_block hi
  obtain ⟨s,he⟩ := card_eq_one.mp
    (show (U \ F.A i).card = 1 by rw [card_sdiff_of_subset hs,hu,F.in_block hi];omega)
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (show s ∈ U \ F.A i by rw [he]; simp)
  refine ⟨s,h1,h2,?_⟩
  refine eq_of_subset_of_card_le (fun _ hr => mem_erase.mpr ⟨fun e => h2 (e ▸ hr),hs hr⟩) ?_
  have := card_erase_add_one h1
  rw [F.in_block hi]
  omega

end Perimeter

end RankCompetition.NR01.Odd.Cubic
