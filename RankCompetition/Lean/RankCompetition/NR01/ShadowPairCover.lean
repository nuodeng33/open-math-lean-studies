module

public import RankCompetition.NR01.ShadowFourClean

/-!
# The hidden vertex count under pair coverage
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


open Real
open scoped Matrix

variable [NeZero n] {T : Submodule ℝ (Fin r → ℝ)}

theorem trace_forward (hn : 3 ≤ n) (e : Fin n) {z : Fin n → ℝ} (hz : z ∈ Gon.hull n) :
    z e + z (e+1+1) - 2*cos (2*theta n)*z (e+1) =
      2*cos (theta n)*(1-cos (2*theta n)) * Gon.mass n z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have h := trace_slack (e-1) i.rev
    rw [sub_add_cancel,← slack_swap i.rev (e-1),sub_add_cancel,
      ← slack_swap i.rev (e+1),← slack_swap i.rev e] at h
    rw [mass_column hn,mul_one,column,column,column,Gon.symm e i,Gon.symm (e+1+1) i,
      Gon.symm (e+1) i,← Gon.rev_entry,← Gon.rev_entry,← Gon.rev_entry]
    exact h
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,map_add]
    linear_combination hx + hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,map_smul]
    linear_combination c * hx

theorem forward_mass {p : Pair n r} (h : SimpleSide p.flip T (r+1-d))
    (F : Restricted n r d) (he : ∀ a, F.H a = p.H a)
    (e : Fin n) (v : Points T p.flip.base) :
    F.dual.massRow e ⬝ᵥ v.val = 2*cos (theta n)*(1-cos (2*theta n)) := by
  obtain ⟨hmem,hm⟩ := (p.flip.big_normalized F.size _).mp (h.sub v.property.1.1)
  have ht := trace_forward F.size e (z := p.flip.image v.val) hmem
  change Gon.mass n (p.flip.image v.val) = 1 at hm
  rw [hm,mul_one] at ht
  have hU (i : Fin n) : F.dual.U i = p.flip.U (i+1) := he _
  simp only [dotProduct,Restricted.massRow,hU,sub_add_cancel,sub_mul,add_mul,mul_assoc,
    sum_sub_distrib,sum_add_distrib,← mul_sum]
  simpa only [p.flip.image_apply,mul_assoc] using ht

def PairCover (W : Submodule ℝ (Fin r → ℝ)) (b : Fin r → ℝ) : Prop :=
  ∀ S : Finset (Fin r), S.card ≤ 2 → ∃ v : Points W b, S ⊆ active v.val

theorem pair_wide (h : PairCover W b) (F : Restricted n r d)
    (he : ∀ e, ∀ v : Points W b,
      F.massRow e ⬝ᵥ v.val = 2*cos (theta n)*(1-cos (2*theta n))) : F.PairWide := by
  intro e
  by_contra! hle
  obtain ⟨v,hv⟩ := h _ (Nat.le_of_lt_succ hle)
  have h0 : F.massRow e ⬝ᵥ v.val ≤ 0 := by
    apply sum_nonpos
    intro s _
    by_cases hs : 0 < F.massRow e s
    · rw [mem_active.mp (hv (mem_filter.mpr ⟨mem_univ _,hs⟩)),mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) (v.property.1.2 _)
  rw [he e v] at h0
  exact (trace_pos F.size).not_ge h0

theorem hidden_pair_count (p : Pair n r) (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (ht : 2*(r+1-d+1) < n) (hd : 1 ≤ d) (hu : d ≤ r)
    (h : SimpleSide p W d) (h' : SimpleSide p.flip T (r+1-d))
    (hw : PairCover W p.base) (hw' : PairCover T p.flip.base) :
    n ≤ 2 * (d * (Fintype.card (Points W p.base) - n) +
      (r+1-d) * (Fintype.card (Points T p.flip.base) - n)) := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨hc,hc'⟩ := counts_sharp p h3 (active_upper h.dim h.simple h.feasible)
    (active_upper h'.dim h'.simple h'.feasible) hu
  obtain ⟨X,hX,hx⟩ := h.available h3 hc
  obtain ⟨Y,hY,hy⟩ := h'.available h3 hc'
  obtain ⟨D,hD,hz⟩ := reverse_available hY
  let F : Restricted n r d := {
    size := h3
    dim := hu
    pos := hd
    H := p.H
    U := fun i => p.U i.rev
    nonneg := p.h_nn
    row_nonneg := fun i => p.u_nn i.rev
    prod := product_rev p
    X := X
    Y := D
    cols := hX
    rows := hD
  }
  have hl := pair_wide hw F (mass_everywhere h F (fun _ => rfl))
  have hr := pair_wide hw' F.dual (forward_mass h' F (fun _ => rfl))
  exact (F.four_bound hn hs ht hl hr).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add hx (hz.trans hy)))
end RankCompetition.NR01.Odd.Cubic
