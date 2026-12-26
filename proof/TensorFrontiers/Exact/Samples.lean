module

public import StructureCompetition.RealProjection.Projection
public import Mathlib.Topology.Algebra.Polynomial

/-! A finite sign table on the real line. Its entries use just
real roots and rational affine combinations. The zero polynomial
contributes no cuts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.RealProjection Polynomial Set Filter Topology
open scoped Polynomial Classical

namespace TensorFrontiers.Exact

def midpoints (D : Finset ℝ) :=
  D.biUnion fun u => D.image fun v => (u+v)/2

def testPoints (D : Finset ℝ) : Finset ℝ :=
  insert 0 (D ∪ D.image (fun a => a-1) ∪ D.image (fun a => a+1) ∪ midpoints D)

theorem sample_between (D : Finset ℝ) (a : ℝ) (ha : a ∉ D) :
    ∃ b ∈ testPoints D, ∀ r ∈ D, r ∉ uIcc a b := by
  let L := D.filter (· < a)
  let U := D.filter (a < ·)
  have hl (r : ℝ) (hr : r ∈ D) (h : r ≤ a) : r ∈ L :=
    Finset.mem_filter.mpr ⟨hr, h.lt_of_ne (by rintro rfl; contradiction)⟩
  have hu (r : ℝ) (hr : r ∈ D) (h : a ≤ r) : r ∈ U :=
    Finset.mem_filter.mpr ⟨hr, h.lt_of_ne (by rintro rfl; contradiction)⟩
  by_cases hL : L.Nonempty
  · let l := L.max' hL
    obtain ⟨hld, hla⟩ := Finset.mem_filter.mp (L.max'_mem hL)
    by_cases hU : U.Nonempty
    · let u := U.min' hU
      obtain ⟨hud, hau⟩ := Finset.mem_filter.mp (U.min'_mem hU)
      change l < a at hla
      change a < u at hau
      have hlm : l < (l+u)/2 := by linarith
      have hum : (l+u)/2 < u := by linarith
      refine ⟨(l+u)/2, Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨l,hld,Finset.mem_image_of_mem (fun v => (l+v)/2) hud⟩)), ?_⟩
      intro r hr hx
      rcases mem_uIcc.mp hx with hx|hx
      · exact hum.not_ge ((U.min'_le _ (hu r hr hx.1)).trans hx.2)
      · exact hlm.not_ge (hx.1.trans (L.le_max' _ (hl r hr hx.2)))
    · refine ⟨l+1, ?_, ?_⟩
      · unfold testPoints
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun a => a+1) hld)))
      intro r hr hx
      rcases mem_uIcc.mp hx with hx|hx
      · exact hU ⟨r, hu r hr hx.1⟩
      · exact (lt_add_one l).not_ge (hx.1.trans (L.le_max' _ (hl r hr hx.2)))
  · by_cases hU : U.Nonempty
    · let u := U.min' hU
      obtain ⟨hud, _⟩ := Finset.mem_filter.mp (U.min'_mem hU)
      refine ⟨u-1, ?_, ?_⟩
      · unfold testPoints
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a => a-1) hud))))
      intro r hr hx
      rcases mem_uIcc.mp hx with hx|hx
      · exact (sub_lt_self u zero_lt_one).not_ge ((U.min'_le _ (hu r hr hx.1)).trans hx.2)
      · exact hL ⟨r, hl r hr hx.2⟩
    · refine ⟨0, Finset.mem_insert_self _ _, fun r hr _ => ?_⟩
      exact (le_total r a).elim (fun h => hL ⟨r, hl r hr h⟩) (fun h => hU ⟨r, hu r hr h⟩)

def zeros (B : Finset ℝ[X]) : Finset ℝ := B.biUnion fun p => p.roots.toFinset

theorem no_zero_sign {a b : ℝ} {B : Finset ℝ[X]}
    (h : ∀ t ∈ zeros B, t ∉ uIcc a b) {p : ℝ[X]} (hp : p ∈ B) :
    SameSign (p.eval a) (p.eval b) := by
  by_cases hz : p = 0
  · simp only [hz, eval_zero]; exact SameSign.refl _
  have hs : (0 : ℝ) ∉ uIcc (p.eval a) (p.eval b) := by
    intro hd
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc (a := a) (b := b)
      p.continuous.continuousOn hd
    exact h t (Finset.mem_biUnion.mpr
      ⟨p, hp, Multiset.mem_toFinset.mpr ((mem_roots hz).mpr he)⟩) ht
  rw [mem_uIcc] at hs
  unfold SameSign
  grind

theorem sample (B : Finset ℝ[X]) (a : ℝ) :
    ∃ b ∈ testPoints (zeros B), ∀ p ∈ B, SameSign (p.eval a) (p.eval b) := by
  by_cases h : a ∈ zeros B
  · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ h))), fun _ _ => SameSign.refl _⟩
  obtain ⟨b, hb, ht⟩ := sample_between _ _ h
  exact ⟨b, hb, fun _ hp => no_zero_sign ht hp⟩

end TensorFrontiers.Exact
