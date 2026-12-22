module

public import StructureCompetition.BinaryForms.EqualGaps

/-! All interior gaps and the closing gap have the same length π/k. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {b r : ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

theorem constant_gaps (S : Finset ℝ)
    (h : ∀ p s q, Gap S (p,s) → Gap S (s,q) → s-p=q-s) :
    ∃ r : ℝ, ∀ u, Gap S u → u.2-u.1=r := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0,fun _ g => (Finset.notMem_empty _ g.left).elim⟩
  | insert t S hl ih =>
    by_cases hn : S.Nonempty
    · let m := S.max' hn
      have ht : Gap (insert t S) (m,t) := by
        rw [←gap_mem,gap_last hn hl]
        exact Finset.mem_insert_self _ _
      refine ⟨t-m,fun u hu => ?_⟩
      rw [←gap_mem,gap_last hn hl,Finset.mem_insert] at hu
      rcases hu with rfl|hu
      · rfl
      have hv := gap_mem.mp hu
      have hc := Finset.one_lt_card.mpr ⟨_,hv.left,_,hv.right,hv.lt.ne⟩
      obtain ⟨p,hp⟩ := penultimate hn hc
      obtain ⟨e,he⟩ := ih
        (fun p s q g k => h p s q (last_extends hl g) (last_extends hl k))
      have hh := h _ _ _ (last_extends hl hp) ht
      exact (he u hv).trans ((he _ hp).symm.trans hh)
    have h₀ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst S
    refine ⟨0,fun u hu => ?_⟩
    have hx : u.1=t := Finset.mem_singleton.mp hu.left
    have hy : u.2=t := Finset.mem_singleton.mp hu.right
    exact (hu.lt.ne (hx.trans hy.symm)).elim

theorem gap_span (hn : S.Nonempty) (hs : ∀ u, Gap S u → u.2-u.1=r) :
    S.max' hn-S.min' hn=((S.card:ℝ)-1)*r := by
  induction S using Finset.induction_on_max with
  | empty => exact (Finset.not_nonempty_empty hn).elim
  | insert t S hl ih =>
    by_cases h : S.Nonempty
    · have hm := S.max'_mem h
      have hh := ih h (fun u g => hs u (last_extends hl g))
      have he : t-S.max' h=r := hs (S.max' h,t) (by
        rw [←gap_mem,gap_last h hl]
        exact Finset.mem_insert_self _ _)
      rw [Finset.max'_insert _ _ h,Finset.min'_insert _ _ h,
        max_eq_left (hl _ hm).le,min_eq_right (hl _ (S.min'_mem h)).le,
        Finset.card_insert_of_notMem (fun ht => (hl t ht).false),Nat.cast_add,Nat.cast_one]
      linarith only [hh,he]
    have e := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    simp

theorem Lift.spacing (h : Lift d P b S w) (hc : 3≤S.card) (hn : Nonconstant d P) :
    (∀ u, Gap S u → u.2-u.1=step S.card) ∧
      ∀ hg : S.Nonempty, S.min' hg+π-S.max' hg=step S.card := by
  have hg := Finset.card_pos.mp (by omega : 0<S.card)
  obtain ⟨r,hr⟩ := constant_gaps S (fun p s q => h.adjacent_width hc hn)
  obtain ⟨p,hp⟩ := penultimate hg (by omega)
  have he : S.min' hg+π-S.max' hg=r := (h.closing_width hc hn hg hp).symm.trans (hr _ hp)
  have hv : r=step S.card := by
    rw [step,eq_div_iff (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hg).ne')]
    linarith only [gap_span hg hr,he]
  exact ⟨fun u hu => (hr _ hu).trans hv,fun _ => he.trans hv⟩

end
end StructureCompetition.BinaryForms
