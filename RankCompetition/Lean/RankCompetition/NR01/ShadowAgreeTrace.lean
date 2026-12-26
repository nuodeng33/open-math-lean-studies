module

public import RankCompetition.NR01.ShadowAgreement

/-!
# Traces for pairs of selected representatives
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

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}

open Real

theorem wide_by_eval (h : Side p V) (hcover : PairCover (normal p V) p.base)
    (F : Perimeter n r d) (he : ∀ x ∈ V, ∀ i,
      weight (F.U (i-1)) x + weight (F.U (i+1)) x -
        2*cos (2*theta n)*weight (F.U i) x =
        2*cos (theta n)*(1-cos (2*theta n)) * p.mass x) : F.PairWide := by
  intro e
  by_contra! hle
  obtain ⟨v,hv⟩ := hcover _ (Nat.le_of_lt_succ hle)
  have h0 : weight (F.massRow e) v.val ≤ 0 := by
    rw [weight_apply]
    apply sum_nonpos
    intro s _
    by_cases hs : 0 < F.massRow e s
    · rw [mem_active.mp (hv (mem_filter.mpr ⟨mem_univ _,hs⟩)),mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) (v.property.1.2 _)
  obtain ⟨hmem,hm,_⟩ := (h.feasible F.size _).mp v.property.1
  have ht := he _ hmem e
  rw [hm,mul_one] at ht
  have hh : weight (F.massRow e) v.val = 2*cos (theta n)*(1-cos (2*theta n)) := by
    simp only [weight_apply,Perimeter.massRow,sub_mul,add_mul,mul_assoc,sum_sub_distrib,
      sum_add_distrib,← mul_sum]
    simpa only [weight_apply,mul_assoc] using ht
  rw [hh] at h0
  exact (trace_pos F.size).not_ge h0

theorem Agree.wide (h : Agree p V T) (hs : Side p V) (ht : Side p.flip T)
    (hcover : PairCover (normal p V) p.base)
    (F : Perimeter n r d) (he : ∀ i, F.U i ∈ T ∧ p.flip.image (F.U i) = column i.rev) :
    F.PairWide := by
  refine wide_by_eval hs hcover F ?_
  intro x hx i
  have e (j : Fin n) := h.image ht hx (he j).1 (he j).2
  rw [e,e,e]
  exact trace_hull F.size i (z := p.image x) (hs.hi hx)

theorem Agree.wide_dual (h : Agree p.flip T V) (hs : Side p V) (ht : Side p.flip T)
    (hcover : PairCover (normal p.flip T) p.flip.base)
    (F : Perimeter n r d) (he : ∀ i, F.H i ∈ V ∧ p.image (F.H i) = column i) :
    F.dual.PairWide := by
  refine wide_by_eval ht hcover F.dual ?_
  intro x hx i
  have e (j : Fin n) : weight (F.dual.U j) x = p.flip.image x (j+1) :=
    h.image hs hx (he _).1 (he _).2
  rw [e,e,e,sub_add_cancel]
  exact trace_forward F.size i (z := p.flip.image x) (ht.hi hx)

theorem joint_selection (h : Agree p V T) (h' : Agree p.flip T V)
    (hs : Side p V) (ht : Side p.flip T)
    (hn : 3 ≤ n) (hd : 1 ≤ d) (hr : d ≤ r)
    (hp : PairCover (normal p V) p.base) (hp' : PairCover (normal p.flip T) p.flip.base)
    {e : Fin n ↪ Points (normal p V) p.base} (he : Selected p V e)
    {f : Fin n ↪ Points (normal p.flip T) p.flip.base} (hf : Selected p.flip T f) :
    ∃ F : Perimeter n r d, (∀ i, F.H i = (e i).val) ∧
      (∀ i, F.U i = (f i.rev).val) ∧ F.PairWide ∧ F.dual.PairWide := by
  have h₁ (i : Fin n) := ((hs.feasible hn _).mp (e i).property.1).1
  have h₂ (i : Fin n) := ((ht.feasible hn _).mp (f i).property.1).1
  let F : Perimeter n r d := {
    size := hn
    dim := hr
    pos := hd
    H := fun i => (e i).val
    U := fun i => (f i.rev).val
    nonneg := fun i => (e i).property.1.2
    row_nonneg := fun i => (f i.rev).property.1.2
    prod := by
      intro a i
      rw [← weight_apply,h.image ht (h₁ i) (h₂ _) (hf _),he,column,← Gon.rev_entry,Fin.rev_rev]
  }
  exact ⟨F,fun _ => rfl,fun _ => rfl,h.wide hs ht hp F (fun _ => ⟨h₂ _,hf _⟩),
    h'.wide_dual hs ht hp' F (fun _ => ⟨h₁ _,he _⟩)⟩

end RankCompetition.NR01.Odd.Cubic
