module

public import StructureCompetition.RealProjection.Cells

/-! A strictly attained sign can be witnessed at a guard root or at either end of a large interval. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {R : Type*} [CommRing R]
variable {x y w : R →+* ℝ} {a b c : ℝ} {q p : R[X]} {B D : Finset R[X]}

def Boundary (B : Finset R[X]) (x : R →+* ℝ) (a : ℝ) :=
  ∃ q ∈ B, q.map x ≠ 0 ∧ value x a q = 0

def Extends (B : Finset R[X]) (p : R[X]) (x y : R →+* ℝ) (a : ℝ) :=
  ∃ b, Match B x a y b ∧ SameSign (value x a p) (value y b p)

lemma regular_near (hn : ¬Boundary B x a) :
    ∀ᶠ t in 𝓝 a, Match B x a x t := by
  unfold Match
  rw [Finset.eventually_all]
  intro q hq
  rcases lt_trichotomy (value x a q) 0 with h|h|h
  · filter_upwards [(value_continuous x q).continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact SameSign.strict_neg h ht
  · have e : q.map x = 0 := by
      by_contra hc
      exact hn ⟨q,hq,hc,h⟩
    exact Eventually.of_forall fun t => by
      simp only [value,e,eval_zero]
      exact SameSign.refl _
  filter_upwards [(value_continuous x q).continuousAt.eventually (lt_mem_nhds h)] with t ht
  exact SameSign.strict_pos h ht

lemma Weak.neighborhood (h : Weak B x a b) (hn : ¬Boundary B x b) :
    {t | Weak B x a t} ∈ 𝓝 b := by
  filter_upwards [regular_near hn] with t ht
  exact fun q hq => (Compatible.transfer (SameSign.refl _) (ht q hq)).mp (h q hq)

lemma signed_derivative (p : R[X]) (x : R →+* ℝ) (r a : ℝ) :
    HasDerivAt (fun t => r * value x t p) (r * value x a (derivative p)) a := by
  have h := ((p.map x).hasDerivAt a).const_mul r
  rw [derivative_map] at h
  exact h

lemma witness {l r s : ℝ} (hl : l < a) (hr : a < r)
    (hd : derivative p ∈ B) (hn : (derivative p).map x ≠ 0)
    (ha : 0 < s * value x a p) :
    ∃ t, Weak B x a t ∧ 0 < s * value x t p ∧
      (Boundary B x t ∨ t = l ∨ t = r) := by
  have hc := isCompact_Icc (a := l) (b := r) |>.inter_right (weak_closed B x a)
  have hm : a ∈ Icc l r ∩ {t | Weak B x a t} := ⟨⟨hl.le,hr.le⟩,(Match.refl _ _ _).weak⟩
  obtain ⟨t,⟨ht,hw⟩,hg⟩ := hc.exists_isMaxOn ⟨a,hm⟩
    ((continuous_const (y := s)).mul (value_continuous x p)).continuousOn
  refine ⟨t,hw,ha.trans_le (hg hm),?_⟩
  by_cases hh : Boundary B x t
  · exact Or.inl hh
  by_cases htl : t = l
  · exact Or.inr (Or.inl htl)
  by_cases htr : t = r
  · exact Or.inr (Or.inr htr)
  have hi : IsLocalMax (fun y => s * value x y p) t :=
    hg.isLocalMax (inter_mem (Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm htl))
      (lt_of_le_of_ne ht.2 htr)) (Weak.neighborhood hw hh))
  have he := hi.hasDerivAt_eq_zero (signed_derivative p x s t)
  exact (hh ⟨derivative p,hd,hn,(mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul ha.ne')⟩).elim

lemma nearby_strict {s : ℝ} (hs : s ≠ 0) (hr : ¬Boundary B x a)
    (hd : derivative p ∈ B) (hn : (derivative p).map x ≠ 0)
    (he : value x a p = 0) : ∃ z, Match B x a x z ∧ 0 < s * value x z p := by
  by_contra! hm
  have h : IsLocalMax (fun y => s * value x y p) a := by
    filter_upwards [regular_near hr] with z hz
    change s * value x z p ≤ s * value x a p
    rw [he,mul_zero]
    exact hm z hz
  have h0 := h.hasDerivAt_eq_zero (signed_derivative p x s a)
  exact hr ⟨derivative p,hd,hn,(mul_eq_zero.mp h0).resolve_left hs⟩

end

end StructureCompetition.RealProjection
