module

public import RankCompetition.NR01.ShadowVisibleCounts

/-!
# Turning active triple coverage into a bound on hidden vertices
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

variable [NeZero n]

theorem trace_hull (hn : 3 ≤ n) (e : Fin n) {z : Fin n → ℝ} (hz : z ∈ Gon.hull n) :
    z (e-1).rev + z (e+1).rev - 2*cos (2*theta n)*z e.rev =
      2*cos (theta n)*(1-cos (2*theta n)) * Gon.mass n z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have h := trace_slack (e-1) i
    rw [sub_add_cancel] at h
    rw [mass_column hn,mul_one]
    simpa only [column,← Gon.rev_entry,Fin.rev_rev] using h
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,map_add]
    linear_combination hx + hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,map_smul]
    linear_combination c * hx

theorem mass_everywhere {p : Pair n r} (h : SimpleSide p W d)
    (F : Restricted n r d) (he : ∀ a, F.U a = p.U a.rev)
    (e : Fin n) (v : Points W p.base) :
    F.massRow e ⬝ᵥ v.val = 2*cos (theta n)*(1-cos (2*theta n)) := by
  obtain ⟨hmem,hm⟩ := (p.big_normalized F.size _).mp (h.sub v.property.1.1)
  have ht := trace_hull F.size e (z := p.image v.val) hmem
  change Gon.mass n (p.image v.val) = 1 at hm
  rw [hm,mul_one] at ht
  simp only [dotProduct,Restricted.massRow,he,sub_mul,add_mul,mul_assoc,sum_sub_distrib,
    sum_add_distrib,← mul_sum]
  simpa only [p.image_apply,mul_assoc] using ht

theorem wide_of_cover {p : Pair n r} (h : SimpleSide p W d)
    (hcover : ∀ S : Finset (Fin r), S.card ≤ 3 → ∃ v : Points W p.base, S ⊆ active v.val)
    (F : Restricted n r d) (he : ∀ a, F.U a = p.U a.rev) : F.Wide := by
  intro e
  by_contra! hle
  obtain ⟨v,hv⟩ := hcover _ (Nat.le_of_lt_succ hle)
  have h0 : F.massRow e ⬝ᵥ v.val ≤ 0 := by
    apply sum_nonpos
    intro s _
    by_cases hs : 0 < F.massRow e s
    · rw [mem_active.mp (hv (mem_filter.mpr ⟨mem_univ _,hs⟩)),mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) (v.property.1.2 _)
  rw [mass_everywhere h F he e v] at h0
  exact (trace_pos F.size).not_ge h0

variable {T : Submodule ℝ (Fin r → ℝ)}

theorem restricted_pair (p : Pair n r) (hn : 3 ≤ n) (hd : 1 ≤ d) (hu : d ≤ r)
    (h : SimpleSide p W d) (h' : SimpleSide p.flip T (r+1-d)) :
    ∃ F : Restricted n r d, (∀ a, F.U a = p.U a.rev) ∧
      F.X.card ≤ d * (Fintype.card (Points W p.base) - n) ∧
      F.Y.card ≤ (r+1-d) * (Fintype.card (Points T p.flip.base) - n) := by
  obtain ⟨hc,hc'⟩ := counts_sharp p hn (active_upper h.dim h.simple h.feasible)
    (active_upper h'.dim h'.simple h'.feasible) hu
  obtain ⟨X,hX,hx⟩ := h.available hn hc
  obtain ⟨Y,hY,hy⟩ := h'.available hn hc'
  obtain ⟨D,hD,hz⟩ := reverse_available hY
  let F : Restricted n r d := {
    size := hn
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
  exact ⟨F,fun _ => rfl,hx,hz.trans hy⟩

/-- A lift meeting every label triple forces a positive proportion of
unselected vertices between the two complementary slices. -/
theorem hidden_lower (p : Pair n r) (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hd : 2 ≤ d) (hu : d ≤ r) (h : SimpleSide p W d) (h' : SimpleSide p.flip T (r+1-d))
    (hcover : ∀ S : Finset (Fin r), S.card ≤ 3 → ∃ v : Points W p.base, S ⊆ active v.val) :
    n ≤ d * (d * (Fintype.card (Points W p.base) - n) +
      (r+1-d) * (Fintype.card (Points T p.flip.base) - n)) := by
  obtain ⟨F,he,hx,hy⟩ := restricted_pair p (by omega) (by omega) hu h h'
  exact (F.hidden_bound hn hs (wide_of_cover h hcover F he) hd).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add hx hy))

end RankCompetition.NR01.Odd.Cubic
