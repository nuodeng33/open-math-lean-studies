import CurveGram
import Mathlib.Data.Finset.Card

/-! Local integral factorization from deletion tests on an alternating form. -/
namespace CurveTensor
open List
variable {I V X B : Type*} [AddCommGroup V] [AddCommGroup B] [DecidableEq I]

def CanDelete (Q : V →+ V →+ ℤ) (j : ℕ) (y : I → V) : Prop :=
  ∃ U : Finset I, U.card ≤ j ∧ ∀ i ∉ U, ∀ l ∉ U, Q (y i) (y l) = 0

theorem Frame.cover {Q : V →+ V →+ ℤ} {v : X → I → V} {all : List (Edge I V)}
    (h : Frame Q v all) (j : ℕ) {es : List (Edge I V)} (hs : es <+ all)
    (hj : all.length ≤ es.length + j) {x : X} {y : I → V}
    (ha : Adjusted (cost Q v x) (v x) es y) : CanDelete Q j y := by
  classical
  let U := (all.toFinset \ es.toFinset).image Edge.i
  refine ⟨U, ?_, ?_⟩
  · have hsub : es.toFinset ⊆ all.toFinset := by
      intro e he
      exact mem_toFinset.mpr (hs.subset (mem_toFinset.mp he))
    apply Finset.card_image_le.trans
    rw [Finset.card_sdiff_of_subset hsub, toFinset_card_of_nodup h.unique,
      toFinset_card_of_nodup (hs.nodup h.unique)]
    omega
  have hz (e : Edge I V) (he : e ∈ all) (hu : e.i ∉ U) :
      Q (y e.i) (y e.j) = 0 := by
    apply (h.edge_value ha hs.subset (hs.nodup h.unique) e he).1
    by_contra hn
    apply hu
    exact Finset.mem_image.mpr ⟨e,Finset.mem_sdiff.mpr
      ⟨mem_toFinset.mpr he, fun h0 => hn (mem_toFinset.mp h0)⟩,rfl⟩
  intro i hi l hl
  by_cases h0 : i = l
  · subst l; exact h.alt _
  obtain ⟨e,he,h1|h2⟩ := h.full i l h0
  · obtain ⟨rfl,rfl⟩ := h1
    exact hz e he hi
  · obtain ⟨rfl,rfl⟩ := h2
    rw [h.skew, hz e he hl, neg_zero]

theorem Residual.independent {S : I → Prop} {G : Forms I V B} (h : Residual S G)
    {i : I} (hi : S i) (x : I → V) (a : V) :
    G (Function.update x i a) = G x := by
  have hm := congrFun (h.2.1 i hi (a - x i)) x
  rw [jump_apply, slot_update, add_sub_cancel] at hm
  exact sub_eq_zero.mp hm

theorem Residual.linear {S : I → Prop} {G : Forms I V B} (h : Residual S G)
    {i : I} (hi : ¬ S i) (x : I → V) (a b : V) :
    G (Function.update x i (a+b)) =
      G (Function.update x i a) + G (Function.update x i b) := by
  let y := Function.update x i 0
  have hy : y i = 0 := by simp [y]
  have hz := h.2.2 i hi y hy
  have H := congrFun (offset_additive h.1 i a b) y
  simp only [jump_apply, Pi.add_apply, slot_update, hy, zero_add, hz, sub_zero] at H
  simpa only [y, Function.update_idem] using H

def factors (Q : V →+ V →+ ℤ) (v : X → I → V)
    (j : ℕ) : AddSubgroup (X → B) :=
  AddSubgroup.closure {f | ∃ (es : List (Edge I V)) (G : Forms I V B),
    j < es.length ∧ Matches (fun _ => False) es ∧
    (∀ i, indices (fun _ => False) es i → ∀ t a, G (Function.update t i a) = G t) ∧
    (∀ i, ¬ indices (fun _ => False) es i → ∀ t a b,
      G (Function.update t i (a+b)) =
        G (Function.update t i a) + G (Function.update t i b)) ∧
    f = fun x => price (cost Q v x) es • G (v x)}

theorem forget_aux (Q : V →+ V →+ ℤ) (v : X → I → V)
    (all : List (Edge I V)) (j : ℕ) :
    generated (B := B) (cost Q v) v all j ≤ factors Q v j := by
  apply (AddSubgroup.closure_le _).mpr
  rintro f ⟨s,G,_,h,hm,hg,rfl⟩
  apply AddSubgroup.subset_closure
  exact ⟨s,G,h,hm,fun _ hi => hg.independent hi,fun _ hi => hg.linear hi,rfl⟩

/-- No scalar division. The result is a subgroup of functions of *all*
parameters x, so residual factors are independent of the parameter. -/
theorem integral_pairs {Q : V →+ V →+ ℤ} {v : X → I → V}
    {all : List (Edge I V)} (h : Frame Q v all) (j : ℕ)
    (F : MultilinearMap (RingHom.id ℤ) (fun _ : I => V) B)
    (hF : ∀ y, CanDelete Q j y → F y = 0) :
    (fun x => F (v x)) ∈ factors Q v j := by
  apply forget_aux Q v all j
  exact signed_decomposition (cost Q v) v all j F
    (fun _ hs hj _ y ha => hF y (h.cover j hs hj ha))

end CurveTensor
