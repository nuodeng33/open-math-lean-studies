module

public import RankCompetition.NR01.ShadowGate

/-!
# Slacks across a common transverse label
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

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)}

structure Push (U : Finset (Fin r)) (t : Fin r) (i j : Fin n) : Prop where
  src : i ∈ F.block U
  out : t ∉ F.A j
  kept : (F.A i).erase t ⊆ F.A j

omit [NeZero n] in
theorem push_exists (g : F.Gate U t a b) (h : i ∈ F.block U) :
    ∃ j, F.Push U t i j := by
  obtain ⟨j,hj,_⟩ := F.move (g.fixed _ h)
  exact ⟨j,h,hj.1,hj.2⟩

omit [NeZero n] in
theorem push_unique (g : F.Gate U t a b)
    (h : F.Push U t i j) (h' : F.Push U t i y) : j = y :=
  (F.move (g.fixed _ h.src)).unique ⟨h.out,h.kept⟩ ⟨h'.out,h'.kept⟩

omit [NeZero n] in
theorem push_away (g : F.Gate U t a b)
    (h : F.Push U t i j) : j ∉ F.block U := fun hj => h.out (g.fixed _ hj)

theorem push_side (g : F.Gate U t a b) (h : i ∈ F.block U)
    (hi : incidentAt a i) (hj : incidentAt a j) (hne : i ≠ j) :
    F.Push U t i j := by
  have hm := g.fixed i h
  have ha : (F.A i).erase t = F.B a := by
    symm
    apply eq_of_subset_of_card_le
    · exact fun _ hr => mem_erase.mpr ⟨(mem_erase.mp (g.left hr)).1,F.contact.mpr hi hr⟩
    have := F.B_size a
    have := card_erase_add_one hm
    rw [F.cols.1] at this
    omega
  have hb : (F.A i).erase t ⊆ F.A j := ha.symm ▸ F.contact.mpr hj
  refine ⟨h,?_,hb⟩
  intro e
  apply hne
  apply F.A_inj
  have he := insert_subset e hb
  rw [insert_erase hm] at he
  exact eq_of_subset_of_card_le he (by rw [F.cols.1,F.cols.1])

omit [NeZero n] in
theorem push_scales (g : F.Gate U t a b) (h : F.Push U t i j) :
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
    have he' : U.erase t = F.A j := by
      apply eq_of_subset_of_card_le hs
      have := card_erase_add_one g.member
      have := g.size
      rw [F.cols.1]
      omega
    exact F.push_away g h (F.mem_block.mpr (by rw [← he']; exact erase_subset _ _))
  have hi : 0 < F.H i p := (F.nonneg _ _).lt_of_ne fun e => hn (mem_active.mpr e.symm)
  have hj : 0 < F.H j p := (F.nonneg _ _).lt_of_ne fun e => hp' (mem_active.mpr e.symm)
  refine ⟨F.H j p / F.H i p,div_pos hj hi,?_⟩
  intro s hs hne
  by_cases e : s = p
  · subst s
    exact (div_mul_cancel₀ _ hi.ne').symm
  have hsi : s ∈ F.A i := by rw [he]; exact mem_erase.mpr ⟨e,hs⟩
  rw [mem_active.mp (h.kept (mem_erase.mpr ⟨hne,hsi⟩)),mem_active.mp hsi,mul_zero]

omit [NeZero n] in
theorem same_ratio (g : F.Gate U t a b) (h : F.Push U t i j) :
    ∃ c : ℝ, 0 < c ∧
      (∀ e, F.B e ⊆ U.erase t → slack n e j = c * slack n e i) ∧
      (∀ e, F.B e ⊆ U → t ∈ F.B e → c * slack n e i < slack n e j) := by
  obtain ⟨c,hc,he⟩ := F.push_scales g h
  have h0 (e : Fin n) (hsub : F.B e ⊆ U) (s : Fin r) (hn : s ≠ t) :
      F.U e s * F.H j s = c * (F.U e s * F.H i s) := by
    by_cases h' : s ∈ F.B e
    · rw [he s (hsub h') hn,mul_left_comm]
    have hzero := not_not.mp (mt F.mem_B.mpr h')
    rw [hzero,zero_mul,zero_mul,mul_zero]
  refine ⟨c,hc,?_,?_⟩
  · intro e hs
    rw [← F.prod,← F.prod,mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hn : s = t
    · subst s
      have hzero : F.U e t = 0 := by
        by_contra hz
        exact notMem_erase _ _ (hs (F.mem_B.mpr hz))
      rw [hzero,zero_mul,zero_mul,mul_zero]
    exact h0 e (hs.trans (erase_subset _ _)) s hn
  intro e hs ht
  have he' : c * (F.U e t * F.H i t) < F.U e t * F.H j t := by
    rw [mem_active.mp (g.fixed _ h.src),mul_zero,mul_zero]
    exact mul_pos ((F.row_nonneg _ _).lt_of_ne (F.mem_B.mp ht).symm)
      ((F.nonneg _ _).lt_of_ne (fun e => h.out (mem_active.mpr e.symm)))
  rw [← F.prod,← F.prod,mul_sum]
  apply sum_lt_sum _ ⟨t,mem_univ _,he'⟩
  intro s _
  by_cases hn : s = t
  · subst s; exact he'.le
  exact (h0 _ hs _ hn).ge

omit [NeZero n] in
theorem push_det (g : F.Gate U t a b) (h : F.Push U t i j) :
    chordDet (root a) (spin n * root a) (root b) (spin n * root b) (root i) (root j) = 0 := by
  have hne : i ≠ j := fun e => F.push_away g h (e ▸ h.src)
  obtain ⟨c,_,he,_⟩ := F.same_ratio g h
  apply slack_lines hne
  rw [he _ g.left,he _ g.right]
  ring

theorem contact_unique (g : F.Gate U t a b) (hx : x ∈ F.block U) (hy : y ∈ F.block U)
    (hax : incidentAt a x) (hay : incidentAt a y) : x = y := by
  by_contra h
  exact F.push_away g (F.push_side g hx hax hay h) hy

end Joint

end RankCompetition.NR01.Odd.Cubic
