module

public import RankCompetition.NR01.ShadowSideOrder

/-!
# Incidences from a pair of fully projected simple slices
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

/-- At each selected point every active coordinate has a unique neighbor obtained
by releasing exactly that coordinate. -/
def Regular {r : ℕ} (H : Fin n → Fin r → ℝ) (d : ℕ) : Prop :=
  (∀ i, (active (H i)).card = d) ∧
  ∀ i s, s ∈ active (H i) → ∃! j, s ∉ active (H j) ∧ (active (H i)).erase s ⊆ active (H j)

/-- A pair of factorizations with all simple vertices selected on both sides
and equality in rank balance. Rows are indexed by their two consecutive zeros. -/
structure Joint (n r d : ℕ) where
  size : 3 ≤ n
  dim : d ≤ r
  pos : 1 ≤ d
  H : Fin n → Fin r → ℝ
  U : Fin n → Fin r → ℝ
  nonneg : ∀ i s, 0 ≤ H i s
  row_nonneg : ∀ a s, 0 ≤ U a s
  prod : ∀ a i, ∑ s, U a s * H i s = slack n a i
  cols : Regular H d
  rows : Regular U (r+1-d)

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

abbrev A (i : Fin n) := active (F.H i)

def B (a : Fin n) := (active (F.U a))ᶜ

omit [NeZero n] in
theorem mem_B : s ∈ F.B a ↔ F.U a s ≠ 0 := by rw [B,mem_compl,mem_active]

omit [NeZero n] in
theorem B_size (a : Fin n) : (F.B a).card + 1 = d := by
  rw [B,card_compl,F.rows.1,Fintype.card_fin]
  have := F.pos
  have := F.dim
  omega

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

omit [NeZero n] in
theorem move (hs : s ∈ F.A i) : ∃! j, s ∉ F.A j ∧ (F.A i).erase s ⊆ F.A j :=
  F.cols.2 i s hs

omit [NeZero n] in
theorem counterpart (hs : s ∉ F.B a) :
    ∃ b, b ≠ a ∧ F.B b ⊆ insert s (F.B a) := by
  have h : s ∈ active (F.U a) := by simpa only [B,mem_compl,not_not] using hs
  obtain ⟨b,⟨hb,hb'⟩,_⟩ := F.rows.2 a s h
  refine ⟨b,fun e => hb (e.symm ▸ h),?_⟩
  intro t ht
  by_cases e : t = s
  · exact mem_insert.mpr (Or.inl e)
  exact mem_insert_of_mem (mem_compl.mpr (fun h' => mem_compl.mp ht
    (hb' (mem_erase.mpr ⟨e,h'⟩))))

end Joint

end RankCompetition.NR01.Odd.Cubic
