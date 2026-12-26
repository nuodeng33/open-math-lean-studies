module

public import TensorFrontiers.TR10.Cubic.Verify.Flags

/-! A two-sided incidence table covers every triangle with opposite orientations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Verify

open Normalize
open Upper.Check (θ)

variable {n m : ℕ} {F : Fin m → Fin 4 → Fin n}
  {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

abbrev Sides (m : ℕ) := Fin (2*m) → Bool → Flag m

def paired (F : Fin m → Fin 4 → Fin n) (S : Sides m) (i : Fin (2*m)) : Bool :=
  step (fun j => cutKey F (S j false)) i &&
  ((S i false).1 != (S i true).1) &&
  (cutKey F (S i false) == cutKey F (S i true)) &&
  (minor F (S i false) == -minor F (S i true))

variable {S : Sides m}

theorem sides_spec (h : ∀ i, paired F S i) (i : Fin (2*m)) :
    (S i false).1 ≠ (S i true).1 ∧
    cut F (S i false) = cut F (S i true) ∧
    minor F (S i false) = -minor F (S i true) := by
  have hu := h i
  simp only [paired,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,key_cut] at hu
  exact ⟨hu.1.1.2,hu.1.2,hu.2⟩

theorem side_eq (h : ∀ i, paired F S i) (i : Fin (2*m)) (d : Bool) :
    cut F (S i d) = cut F (S i false) := by
  cases d
  · rfl
  exact (sides_spec h i).2.1.symm

theorem side_inj (h : ∀ i, paired F S i) :
    Function.Injective (fun i => cut F (S i false)) := by
  intro i j he
  apply step_injective (key := fun k => cutKey F (S k false)) _ (key_cut.mpr he)
  intro u
  have hu := h u
  simp only [paired,Bool.and_eq_true] at hu
  exact hu.1.1.1

theorem has_side (h : ∀ i, paired F S i) (x : Flag m) :
    ∃ i d, S i d = x := by
  let g : Fin (2*m) × Bool → Flag m := Function.uncurry S
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    refine ⟨?_, by simp [Flag]; omega⟩
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    change S i a = S j b at he
    have e := side_inj h ((side_eq h i a).symm.trans
      ((congrArg (cut F) he).trans (side_eq h j b)))
    subst j
    cases a <;> cases b
    · rfl
    · exact False.elim ((sides_spec h i).1 (congrArg Prod.fst he))
    · exact False.elim ((sides_spec h i).1 (congrArg Prod.fst he.symm))
    rfl
  obtain ⟨⟨i,d⟩,he⟩ := hg.2 x
  exact ⟨i,d,he⟩

theorem indices (hc : Upper.Circuits θ F p c) (h : ∀ i, paired F S i)
    {K : Finset (Fin n)} (hk : K.card=3) (hs : ∃ t, K ⊆ supp (p t)) :
    ∃ i, cut F (S i false) = K := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨a,ha⟩ := flag_of_three hc hk ht
  obtain ⟨i,d,hi⟩ := has_side h (t,a)
  exact ⟨i,(side_eq h i d).symm.trans (hi.symm ▸ ha)⟩

theorem side_set (hc : Upper.Circuits θ F p c) (h : ∀ i, paired F S i)
    (i : Fin (2*m)) {K : Finset (Fin n)} (he : cut F (S i false) = K) :
    (univ.filter fun t => K ⊆ supp (p t)) = {(S i false).1,(S i true).1} := by
  ext t
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro hs
    obtain ⟨a,ha⟩ := flag_of_three hc (he ▸ cut_size hc (S i false)) hs
    obtain ⟨j,d,hj⟩ := has_side h (t,a)
    have e := side_inj h (show cut F (S j false) = cut F (S i false) by
      rw [← side_eq h j d,hj,ha,he])
    subst j
    cases d
    · exact Or.inl (congrArg Prod.fst hj.symm)
    exact Or.inr (congrArg Prod.fst hj.symm)
  have hh (d : Bool) : K ⊆ supp (p (S i d).1) := by
    rw [← he, ← side_eq h i d, cut_supp hc]
    exact erase_subset _ _
  rintro (rfl | rfl)
  · exact hh false
  exact hh true

theorem two (hc : Upper.Circuits θ F p c) (h : ∀ i, paired F S i)
    (K : Finset (Fin n)) (hk : K.card=3) (hs : ∃ t, K ⊆ supp (p t)) :
    (univ.filter fun t => K ⊆ supp (p t)).card = 2 := by
  obtain ⟨i,he⟩ := indices hc h hk hs
  rw [side_set hc h i he,card_pair (sides_spec h i).1]

end TensorFrontiers.TR10.Cubic.Verify
