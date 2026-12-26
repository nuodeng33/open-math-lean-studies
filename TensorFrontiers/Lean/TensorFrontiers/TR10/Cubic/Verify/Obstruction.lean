module

public import TensorFrontiers.TR10.Cubic.Verify.Witness

/-! Three nonzero readouts use the same two distant marks and incompatible first variations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Verify

open Normalize
open Upper.Check (tag group vertex θ)

namespace Witness

variable {n m : ℕ} (w : Witness n m)

theorem far {i j : Fin 12} (hi : chosen i) (hj : chosen j) (hne : group i ≠ group j) :
    Local.Far (w.mark i hi).C (w.mark j hj).C := by
  have h₁ : tag (w.corner i) = some (group i) := Upper.Check.vertex_tag _ _ _
  have h₂ : tag (w.corner j) = some (group j) := Upper.Check.vertex_tag _ _ _
  refine ⟨?_,?_,?_⟩
  · refine Finset.disjoint_left.mpr (fun t ht hu => ?_)
    have hp : w.p t (w.corner i) ≠ 0 := layer_iff.mp ht
    have hq : w.p t (w.corner j) ≠ 0 := layer_iff.mp hu
    exact hq (w.data.closed.separate t _ _ _ _ h₁ h₂ hne hp)
  · intro t ht
    exact w.data.vanish h₁ h₂ hne (layer_iff.mp ht)
  intro t ht l hl
  have hq : w.p t (w.corner j) ≠ 0 := layer_iff.mp ht
  change l ∈ (ordinary w.p (w.corner i)).image Sum.inl at hl
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
  change w.p t k = 0
  by_contra hw
  have ha := w.near_of_share h₁ (hood_iff.mp (mem_filter.mp hk).1)
  have hb := w.near_of_share h₂ (show shares w.p (w.corner j) k from ⟨t,hq,hw⟩)
  exact hne (Option.some.inj (ha.symm.trans hb))

theorem apart {i j : Fin 12} (hi : chosen i) (hj : chosen j) (hne : group i ≠ group j) :
    Local.Apart (w.mark i hi).C (w.mark j hj).C :=
  ⟨w.far hi hj hne,w.far hj hi hne.symm⟩

theorem two_slots (t : Fin m) (i : Fin 12) (h : w.p t (w.corner i) ≠ 0) :
    w.F t 2 = w.corner i ∨ w.F t 3 = w.corner i := by
  obtain ⟨s,hs⟩ := Upper.Check.support w.signed h
  have ht : tag (w.F t s) = some (group i) := by
    rw [hs]
    exact Upper.Check.vertex_tag _ _ _
  have hr := Upper.Check.row_ok (w.cochain t)
  fin_cases s
  · have he := ht.symm.trans hr.left
    contradiction
  · have he := ht.symm.trans hr.right
    contradiction
  · exact Or.inl hs
  exact Or.inr hs

theorem no_face (t : Fin m) :
    w.p t (w.corner 0) = 0 ∨ w.p t (w.corner 1) = 0 ∨ w.p t (w.corner 2) = 0 := by
  have hab : w.corner 0 ≠ w.corner 1 :=
    (Upper.Check.triples w.large).distinct 0 |>.ne (show (0 : Fin 3) ≠ 1 by decide)
  have had : w.corner 0 ≠ w.corner 2 :=
    (Upper.Check.triples w.large).distinct 0 |>.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hbd : w.corner 1 ≠ w.corner 2 :=
    (Upper.Check.triples w.large).distinct 0 |>.ne (show (1 : Fin 3) ≠ 2 by decide)
  by_contra! h
  have a := w.two_slots t 0 h.1
  have b := w.two_slots t 1 h.2.1
  have d := w.two_slots t 2 h.2.2
  grind

theorem selected (i : Fin 12) (hi : chosen i) (h : group i = 0)
    (q : Fin 3) (he : w.corner i = Upper.Check.corners w.large 0 q) :
    Local.Readout w.data.T (w.mark i hi) (w.mark 3 (by simp [chosen]))
      (w.mark 6 (by simp [chosen])) := by
  refine ⟨w.apart _ _ (by rw [h];decide),w.apart _ _ (by rw [h];decide),
    w.apart _ _ (by decide), ?_, ?_⟩
  · change w.data.H (w.corner i) (w.corner 3) (w.corner 6) =
      ∑ u, w.c u * w.data.A u (w.corner i) * w.data.A u (w.corner 3) * w.data.A u (w.corner 6)
    rw [he]
    exact Upper.Check.readout w.large w.signed w.zero w.span w.cochain q
  change w.data.H (w.corner i) (w.corner 3) (w.corner 6) ≠ 0
  rw [he]
  exact Upper.Check.nonzero w.large w.signed w.zero w.span w.cochain w.cup q

def certificate : Local.Certificate w.data.T (embed w.p) w.c where
  a := w.mark 0 (by simp [chosen])
  b := w.mark 1 (by simp [chosen])
  d := w.mark 2 (by simp [chosen])
  h := w.mark 3 (by simp [chosen])
  l := w.mark 6 (by simp [chosen])
  no_face := w.no_face
  period := Upper.Check.ring_trace w.large w.signed w.zero w.span w.cochain 0
    (w.periods 0 (Or.inl rfl))
  first := w.selected 0 (by simp [chosen]) rfl 0 rfl
  second := w.selected 1 (by simp [chosen]) rfl 1 rfl
  third := w.selected 2 (by simp [chosen]) rfl 2 rfl

/-- The ordinary degeneration exists, while no symmetric sequence with
the same budget can converge to the constructed tensor. -/
theorem obstruction [NeZero m] {k : ℕ} (e : Fin k ≃ Fin n ⊕ Fin m) :
    Symmetric (encode e w.data.T) ∧ Border (encode e w.data.T) m ∧
      ¬ SymBorder (encode e w.data.T) m := by
  exact ⟨(w.data.upper e).2, by simpa only [Fintype.card_fin] using (w.data.upper e).1,
    by simpa only [Fintype.card_fin] using
      not_symBorder_of_no_escape e w.geometry w.certificate.no_escape⟩

end Witness
end TensorFrontiers.TR10.Cubic.Verify
