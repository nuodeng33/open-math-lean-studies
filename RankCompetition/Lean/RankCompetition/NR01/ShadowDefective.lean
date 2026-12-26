module

public import RankCompetition.NR01.ShadowSelected
public import RankCompetition.NR01.SubsetCircle

/-!
# Counting corners that fail the simplicity criterion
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


def hidden (e : Fin n ↪ Points (normal p V) p.base) : Finset (Points (normal p V) p.base) :=
  (univ.image e)ᶜ

theorem hidden_size (e : Fin n ↪ Points (normal p V) p.base) :
    (hidden (p := p) (V := V) e).card = Fintype.card (Points (normal p V) p.base) - n := by
  rw [hidden,card_compl,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]

theorem hidden_iff {e : Fin n ↪ Points (normal p V) p.base}
    {v : Points (normal p V) p.base} :
    v ∈ hidden (p := p) (V := V) e ↔ v ∉ Set.range e := by
  simp [hidden,Set.mem_range]

def cornerShadow (p : Pair n r) (v : Fin r → ℝ) : Finset (Fin n) :=
  univ.filter fun i => p.image v = column i

def edgeShadow (p : Pair n r) (v : Fin r → ℝ) : Finset (Fin n) :=
  univ.filter fun i => p.image v i = 0

theorem cornerShadow_size (hn : 3 ≤ n) (v : Fin r → ℝ) :
    (cornerShadow p v).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact column_inj hn ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

omit [NeZero n] in
theorem span_circle {x : Fin n → ℝ} (hx : x ∈ hull n) : Restriction.Circular id x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [show column i = G i from funext fun j => Gon.symm j i]
    exact Restriction.circular_row i
  | zero => exact Restriction.Circular.zero _
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul t _ _ hx => exact hx.smul t

theorem Side.edgeShadow_size (h : Side p V) (hn : 3 ≤ n)
    (v : Points (normal p V) p.base) : (edgeShadow p v.val).card ≤ 2 := by
  obtain ⟨hm,hh,_⟩ := (h.feasible hn _).mp v.property.1
  refine (span_circle (show p.image v.val ∈ hull n from h.hi hm)).few Function.injective_id ?_
  intro hz
  rw [Pair.mass,LinearMap.comp_apply,hz,map_zero] at hh
  exact zero_ne_one hh

def defective (p : Pair n r) (V : Submodule ℝ (Fin r → ℝ)) : Finset (Fin n) :=
  univ.filter fun i =>
    ¬ (Vertex (normal p V) p.base (p.H i) ∧ BasisSet (normal p V) (active (p.H i)))

theorem not_defective : i ∉ defective p V ↔
    Vertex (normal p V) p.base (p.H i) ∧ BasisSet (normal p V) (active (p.H i)) := by
  simp only [defective,mem_filter,mem_univ,true_and,not_not]

theorem Facing.defective_size (h : Facing p V T) (hn : 3 ≤ n) :
    (defective p V).card ≤ Fintype.card (Points (normal p V) p.base) - n +
      2 * (Fintype.card (Points (normal p.flip T) p.flip.base) - n) := by
  obtain ⟨e,he⟩ := h.left.selected hn
  obtain ⟨f,hf⟩ := h.right.selected hn
  let D := hidden (p := p) (V := V) e
  let E := hidden (p := p.flip) (V := T) f
  let C := D.biUnion fun v => cornerShadow p v.val
  let B := E.biUnion fun v => edgeShadow p.flip v.val
  have sub : defective p V ⊆ C ∪ B := by
    intro i hi
    by_contra hm
    apply (not_defective.mpr (h.corner hn (i := i) (he.corner h.left hn ?_)
      (hf.twoEnds h.right hn ?_))) hi
    · intro v hv
      by_contra hv'
      exact hm (mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨v,hidden_iff.mpr hv',
        mem_filter.mpr ⟨mem_univ _,hv⟩⟩)))
    intro v hv
    by_contra hv'
    exact hm (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨v,hidden_iff.mpr hv',
      mem_filter.mpr ⟨mem_univ _,hv⟩⟩)))
  apply (card_le_card sub).trans
  apply (card_union_le C B).trans
  apply Nat.add_le_add
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun v (_ : v ∈ D) => cornerShadow_size (p := p) hn v.val)).trans
    rw [sum_const,smul_eq_mul,mul_one,hidden_size]
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun v (_ : v ∈ E) => h.right.edgeShadow_size hn v)).trans
    rw [sum_const,smul_eq_mul,hidden_size,mul_comm]
end RankCompetition.NR01.Odd.Cubic
