module

public import StructureCompetition.PencilSelection.Position

/-!
# A continuous single selection is impossible

PENCIL-SELECTION.md §3. The obstruction needs one real position on
the undisturbed pencil, bounded continuous positions over the affine
line, and no assumptions on the size of the operands themselves.
The compact formulation includes a half-turn as well as a circle.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G : ℝ[X]} {s t : ℝ → ℝ}

theorem positions_exist (h : selects P F G) (hg : G.Monic) (he : G.natDegree = 20)
    (x R : ℝ) : ∃ s t, R < |s-t| ∧ atPositions P F G x s t := by
  obtain ⟨d,hd,e,hl,hz,s,t,hn,hr,h₁,h₂⟩ := h 1 x (Or.inl one_ne_zero) R
  obtain ⟨p,hp,hs,hv⟩ := marked_position hg he hd hl h₁
  obtain ⟨q,hq,ht,hw⟩ := marked_position hg he hd hl h₂
  have ha : F+d+C s*(G+e) ∈ P.plane p q := by
    simpa only [sub_add_cancel] using
      (P.plane p q).add_mem (V_le_plane P p q hv) (plane_left P p q)
  have hb : F+d+C t*(G+e) ∈ P.plane p q := by
    simpa only [sub_add_cancel] using
      (P.plane p q).add_mem (V_le_plane P p q hw) (plane_right P p q)
  have hj := augment_le (augment_le (V_le_plane P p q) ha) hb
  rw [plane_interpolate P hn] at hj
  refine ⟨s,t,hr,hn,p,q,hp,hq,hs,ht,hj ?_⟩
  have hh := (P.plane (F+d) (G+e)).add_mem (plane_left P _ _)
    (mul_C_mem x (plane_right P _ _))
  rw [map_one,one_mul] at hz
  rw [mul_add,add_add_add_comm,hz,add_zero] at hh
  exact hh

theorem bounded_fixed (hs : Continuous s) (h : ∃ C : ℝ, ∀ t : ℝ, |s t| ≤ C) :
    ∃ t : ℝ, s t = t := by
  obtain ⟨B,hb⟩ := h
  have hf : Continuous (fun t => s t-t) := hs.sub continuous_id
  have hm : 0 ≤ s (-B)-(-B) := sub_nonneg.mpr (abs_le.mp (hb _)).1
  have hp : s B-B ≤ 0 := sub_nonpos.mpr (abs_le.mp (hb _)).2
  obtain ⟨x,hx⟩ := intermediate_value_univ B (-B) hf (show (0:ℝ) ∈
    Set.Icc (s B-B) (s (-B)-(-B)) from ⟨hp,hm⟩)
  exact ⟨x,sub_eq_zero.mp hx⟩

theorem no_single_rule (hf : F.Monic) (hd : F.natDegree = 24)
    (hg : G.Monic) (he : G.natDegree = 20)
    (hu : ∀ x y, mark P F G x → mark P F G y → x = y)
    (hs : Continuous s) (ht : Continuous t)
    (hb : ∃ B : ℝ, ∀ x, |s x| ≤ B) (hc : ∃ C : ℝ, ∀ x, |t x| ≤ C)
    (hr : ∀ x, atPositions P F G x (s x) (t x)) : False := by
  obtain ⟨a,ha⟩ := bounded_fixed hs hb
  obtain ⟨b,hb⟩ := bounded_fixed ht hc
  have h₁ := hr a
  have h₂ := (hr b).flip
  rw [ha] at h₁
  rw [hb] at h₂
  have heq := hu _ _ (h₁.hits hf hd hg he) (h₂.hits hf hd hg he)
  subst b
  exact (hr a).1 (ha.trans hb.symm)

theorem no_compact_rule {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (hf : F.Monic) (hd : F.natDegree = 24) (hg : G.Monic) (he : G.natDegree = 20)
    (hu : ∀ x y, mark P F G x → mark P F G y → x = y)
    {u : ℝ → K} {a b : K → ℝ} (hc : Continuous u) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x, atPositions P F G x (a (u x)) (b (u x))) : False := by
  have bound (f : K → ℝ) (hf : Continuous f) : ∃ B : ℝ, ∀ x : ℝ, |(f ∘ u) x| ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨B,fun x => by simpa using hB (u x) (Set.mem_univ _)⟩
  exact no_single_rule hf hd hg he hu (ha.comp hc) (hb.comp hc) (bound a ha) (bound b hb) h

end
end StructureCompetition.PencilSelection
