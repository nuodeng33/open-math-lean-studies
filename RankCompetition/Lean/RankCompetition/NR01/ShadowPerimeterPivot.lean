module

public import RankCompetition.NR01.ShadowPerimeter

/-!
# Transverse motions with unrestricted destination supports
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


variable {U : Finset (Fin r)} {e : Fin n} {c : ℝ}

structure Fixed (U : Finset (Fin r)) (t : Fin r) : Prop where
  size : U.card = d+1
  mem : t ∈ U
  omitted : ∀ i, ¬ U.erase t ⊆ F.A i

omit [NeZero n] in
theorem Fixed.fixed {F : Perimeter n r d} (g : F.Fixed U t)
    (i : Fin n) (h : i ∈ F.block U) : t ∈ F.A i := by
  obtain ⟨p,_,_,he⟩ := F.missing g.size h
  by_contra hn
  have ht : t = p := by
    by_contra h'
    exact hn (by rw [he]; exact mem_erase.mpr ⟨h',g.mem⟩)
  exact g.omitted i (by rw [ht,he])

structure Push (U : Finset (Fin r)) (t : Fin r) (i j : Fin n) : Prop where
  src : i ∈ F.block U
  out : t ∉ F.A j
  kept : (F.A i).erase t ⊆ F.A j

omit [NeZero n] in
theorem push_exists (g : F.Fixed U t) (h : i ∈ F.block U) (hi : F.ready i) :
    ∃ j, F.Push U t i j := by
  obtain ⟨j,hj⟩ := hi.2 _ (g.fixed _ h)
  exact ⟨j,h,hj.1,hj.2⟩

omit [NeZero n] in
theorem push_away (g : F.Fixed U t)
    (h : F.Push U t i j) : j ∉ F.block U := fun hj => h.out (g.fixed _ hj)

omit [NeZero n] in
theorem push_scales (g : F.Fixed U t) (h : F.Push U t i j) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ U, s ≠ t → F.H j s = c * F.H i s := by
  obtain ⟨p,hp,hn,he⟩ := F.missing g.size h.src
  have hp' : p ∉ F.A j := by
    intro hp'
    have hs : U.erase t ⊆ F.A j := by
      intro s hs
      obtain ⟨hst,hsu⟩ := mem_erase.mp hs
      by_cases e : s = p
      · exact e.symm ▸ hp'
      exact h.kept (mem_erase.mpr ⟨hst,by rw [he];exact mem_erase.mpr ⟨e,hsu⟩⟩)
    exact g.omitted j hs
  have hi : 0 < F.H i p := (F.nonneg _ _).lt_of_ne fun e => hn (mem_active.mpr e.symm)
  have hj : 0 < F.H j p := (F.nonneg _ _).lt_of_ne fun e => hp' (mem_active.mpr e.symm)
  refine ⟨F.H j p / F.H i p,div_pos hj hi,?_⟩
  intro s hs hne
  by_cases e : s = p
  · subst s
    exact (div_mul_cancel₀ _ hi.ne').symm
  have hsi : s ∈ F.A i := by rw [he]; exact mem_erase.mpr ⟨e,hs⟩
  rw [mem_active.mp (h.kept (mem_erase.mpr ⟨hne,hsi⟩)),mem_active.mp hsi,mul_zero]

def Scales (U : Finset (Fin r)) (t : Fin r) (x y : Fin n) (c : ℝ) :=
  ∀ s ∈ U, s ≠ t → F.H y s = c * F.H x s

omit [NeZero n] in
theorem transfer_slack (g : F.Fixed U t) (h : F.Push U t i j)
    (hsc : F.Scales U t i j c) (he : F.B e ⊆ U) :
    slack n e j = c * slack n e i + F.U e t * F.H j t := by
  rw [← F.prod,← F.prod,← sum_erase_add _ _ (mem_univ t),← sum_erase_add _ (fun s => F.U e s * F.H i s)
    (mem_univ t),mem_active.mp (g.fixed _ h.src),mul_zero,add_zero,mul_sum]
  congr 1
  apply sum_congr rfl
  intro s hs
  by_cases u : s ∈ F.B e
  · rw [hsc _ (he u) (mem_erase.mp hs).1,mul_left_comm]
  have hz := not_not.mp (mt F.mem_B.mpr u)
  rw [hz,zero_mul,zero_mul,mul_zero]


omit [NeZero n] in
theorem transfer_zero (g : F.Fixed U t) (h : F.Push U t i j)
    (hsc : F.Scales U t i j c) (he : F.B e ⊆ U.erase t) :
    slack n e j = c * slack n e i := by
  rw [F.transfer_slack g h hsc (he.trans (erase_subset _ _))]
  have hzero : F.U e t = 0 := by
    by_contra hn
    exact notMem_erase _ _ (he (F.mem_B.mpr hn))
  rw [hzero,zero_mul,add_zero]

theorem next_support
    (hx : e ∈ F.block U) (hy : e+1 ∈ F.block U) (g : F.Fixed U t) (he : F.dual.regular e) :
    t ∈ F.B e := by
  by_contra hn
  have hEq (z : Fin n) (hz : z ∈ F.block U) (hs : F.B e ⊆ F.A z) :
      insert t (F.B e) = F.A z := by
    apply eq_of_subset_of_card_le (insert_subset (g.fixed _ hz) hs)
    rw [card_insert_of_notMem hn,F.B_size he,F.in_block hz]
  exact (cyclic_step F.size e).1 (F.A_inj
    ((hEq _ hx (F.B_left _)).symm.trans (hEq _ hy (F.B_right _))))

end Perimeter

end RankCompetition.NR01.Odd.Cubic
