module

public import RankCompetition.NR01.ShadowDirty

/-!
# The selected points saturate their active counts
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

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable [NeZero n]

theorem counts_sharp (p : Pair n r) (hn : 3 ≤ n)
    (ha : ∀ i, (active (p.H i)).card ≤ d) (hb : ∀ i, (active (p.U i)).card ≤ r+1-d)
    (hd : d ≤ r) :
    (∀ i, (active (p.H i)).card = d) ∧ ∀ i, (active (p.U i)).card = r+1-d := by
  have hh (a i : Fin n) (hi : incidentAt a i) :
      (active (p.U a.rev))ᶜ ⊆ active (p.H i) := by
    have hz := (zero_at hn).mpr hi
    rw [← product_rev p] at hz
    intro s hs
    exact mem_active.mpr ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (p.u_nn a.rev k) (p.h_nn i k))).mp hz s (mem_univ _))).resolve_left
      (fun e => mem_compl.mp hs (mem_active.mpr e)))
  have both (i : Fin n) : (active (p.H i)).card = d ∧
      (active (p.U i.rev)).card = r+1-d := by
    let L := (active (p.U i.rev))ᶜ
    have hl : L ⊆ active (p.H i) := hh i i (Or.inl rfl)
    have hr : L ⊆ active (p.H (i+1)) := hh i (i+1) (Or.inr rfl)
    have hlt : L.card < d := by
      by_contra! h
      exact (cyclic_step hn i).1 (supports_injective p hn
        ((eq_of_subset_of_card_le hl ((ha i).trans h)).symm.trans
          (eq_of_subset_of_card_le hr ((ha _).trans h))))
    have hcard : L.card = d-1 ∧ (active (p.U i.rev)).card = r+1-d := by
      have ht := hb i.rev
      unfold L at *
      rw [card_compl,Fintype.card_fin] at hlt ⊢
      omega
    have hss : L ⊂ active (p.H i) := by
      refine ⟨hl,?_⟩
      intro hs
      have hx : active (p.H i) ⊆ active (p.H (i+1)) := hs.trans hr
      have hpos : 0 < slack n (i-1) (i+1) := by
        apply ((upper n hn).nonneg _ _).lt_of_ne
        intro e
        have he := (zero_at hn).mp e.symm
        rcases he with he|he
        · have h := congrArg (· + 1) he
          rw [sub_add_cancel] at h
          exact (cyclic_step hn i).2 h.symm
        rw [sub_add_cancel] at he
        exact (cyclic_step hn i).1 he.symm
      rw [← product_rev p] at hpos
      have hprev := hh (i-1) i (Or.inr (sub_add_cancel i 1).symm)
      apply hpos.ne'
      refine sum_eq_zero ?_
      intro s _
      by_cases he : p.U (i-1).rev s = 0
      · exact mul_eq_zero_of_left he _
      exact mul_eq_zero_of_right _ (mem_active.mp (hx (hprev
        (mem_compl.mpr (fun e => he (mem_active.mp e))))))
    have := card_lt_card hss
    exact ⟨le_antisymm (ha i) (by omega),hcard.2⟩
  exact ⟨fun i => (both i).1,fun i => by simpa using (both i.rev).2⟩

omit [NeZero n] in
theorem reverse_available {H : Fin n → Fin r → ℝ} {X : Finset (Fin n)}
    (h : Available H d X) :
    ∃ Y, Available (fun i : Fin n => H i.rev) d Y ∧ Y.card ≤ X.card := by
  refine ⟨X.image Fin.rev,⟨fun _ => h.1 _,?_⟩,card_image_le⟩
  intro i hi s hs
  have hne : i.rev ∉ X := fun e => hi (mem_image.mpr ⟨i.rev,e,Fin.rev_rev _⟩)
  obtain ⟨j,hj⟩ := h.2 _ hne _ hs
  exact ⟨j.rev,by simpa only [Fin.rev_rev] using hj⟩

structure SimpleSide (p : Pair n r) (W : Submodule ℝ (Fin r → ℝ)) (d : ℕ) : Prop where
  sub : W ≤ p.bigDir
  feasible : ∀ i, Feasible W p.base (p.H i)
  dim : finrank ℝ W = d
  simple : ∀ x : Points W p.base, BasisSet W (active x.val)

theorem SimpleSide.no_ray {p : Pair n r} (h : SimpleSide p W d) (hn : 3 ≤ n) : NoRay W :=
  fun z hz hp => p.big_no_ray hn z (h.sub hz) hp

theorem SimpleSide.available {p : Pair n r} (h : SimpleSide p W d) (hn : 3 ≤ n)
    (hc : ∀ i, (active (p.H i)).card = d) :
    ∃ X, Available p.H d X ∧ X.card ≤ d * (Fintype.card (Points W p.base) - n) :=
  visible_counts (columns_injective p hn) h.dim h.simple h.feasible hc (h.no_ray hn)

end RankCompetition.NR01.Odd.Cubic
