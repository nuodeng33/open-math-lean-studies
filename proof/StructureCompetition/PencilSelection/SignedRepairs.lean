module

public import StructureCompetition.PencilSelection.CubicRoots

/-!
# Opposite cubic corrections on the same one-direction pencil

ONE-DIRECTION.md §2. The negative position needs a positive cubic
and the positive one a negative cubic. Each is bounded away from
zero after undoing the dilation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem seed_cubic_roots (z : InBox) :
    let D := seedChart z.val
    let P := seedPrefix z.val
    ∃ t u, CubicRoot D P t ∧ CubicRoot D P u ∧
      |t+599313/1000000| < 1/2^19 ∧ t < 0 ∧
      |u-515264/1000000| < 1/2^19 ∧ 0 < u ∧
      1/2^14 < (D.fiber P t).correction P ∧ (D.fiber P u).correction P < -(1/2^14) := by
  obtain ⟨hl,hr⟩ := cubic_endpoints_ok z
  obtain ⟨x,hx⟩ := cubic_window_root z _ hl
  obtain ⟨y,hy⟩ := cubic_window_root z _ hr
  obtain ⟨ha,hb,hc⟩ := cubic_guards_ok z x y
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
  let P := seedPrefix z.val
  let D := seedChart z.val
  have h₁ : 0 < 16384*(D.fiber P x.val).correction P-(1:ℕ) := CheckedScalar.pos hu
  have h₂ : 16384*(D.fiber P y.val).correction P+(1:ℕ) < 0 := CheckedScalar.neg hv
  refine ⟨x.val,y.val,cubic_guard_spec _ _ ha hx,cubic_guard_spec _ _ hb hy,
    (left_cubic_window x).1,(left_cubic_window x).2,
    (right_cubic_window y).1,(right_cubic_window y).2,?_,?_⟩
  · change 1/2^14 < (D.fiber P x.val).correction P
    push_cast at h₁
    linarith only [h₁]
  change (D.fiber P y.val).correction P < -(1/2^14)
  push_cast at h₂
  linarith only [h₂]

variable {P : Prefix} {A G p : ℝ[X]} {s t : ℝ}

theorem monicTwelve.dilate (h : monicTwelve p) (hs : s ≠ 0) :
    monicTwelve (PencilSelection.dilate s 12 p) := by
  have hd := (dilate_degree hs 12 p).trans h.2
  refine ⟨?_,hd⟩
  rw [Monic,← coeff_natDegree,hd,dilate_coeff hs le_rfl,Nat.sub_self,pow_zero,one_mul]
  simpa only [h.2] using h.1.coeff_natDegree

theorem mark.scaled (h : mark P A G t) (hs : s ≠ 0) :
    mark (scaledPrefix s P) (dilate s 24 A) (dilate s 20 G) (s^4*t) := by
  obtain ⟨p,hp,q,hq,hm,hn,he⟩ := h
  refine ⟨_,scaled_V hs P le_rfl p hp,_,scaled_V hs P le_rfl q hq,
    hm.dilate hs,hn.dilate hs,?_⟩
  have ht := scaled_V hs P (by decide : 12 ≤ 24) _ he
  rw [dilate_sub,dilate_add,dilate_offset (by decide : 20 ≤ 24),
    show 24=12+12 from rfl,dilate_mul] at ht
  exact ht

end
end StructureCompetition.PencilSelection
