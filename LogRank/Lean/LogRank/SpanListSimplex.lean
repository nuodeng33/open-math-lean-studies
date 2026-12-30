module

public import LogRank.SpanListMenu
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Use positive coefficients on at most the dimension plus one
actual column indices for each point in a finite convex hull. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def Represents (u : Y → E) (c : E) (V : Finset Y) (k : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (v : J → Y) (w : J → ℝ),
    Fintype.card J ≤ k ∧ (∀ i, v i ∈ V) ∧ AffineIndependent ℝ (u ∘ v) ∧
    (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • u (v i) = c

theorem simplex {u : Y → E} {c : E} {V : Finset Y}
    (h : c ∈ hull u V) (hk : finrank ℝ E < k) :
    ∃ T ⊆ V, T.card ≤ k ∧ Represents u c T k := by
  obtain ⟨J,inst,z,w,hz,hind,hw,ht,he⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hh (j : J) : ∃ y ∈ V, u y = z j := hz (Set.mem_range_self _)
  choose v hv hu using hh
  have h₁ : Fintype.card J ≤ k := hind.card_le_finrank_succ.trans
    ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans hk)
  have h₂ : u ∘ v = z := funext hu
  refine ⟨univ.image v,image_subset_iff.mpr (fun j _ => hv j),card_image_le.trans ?_,
    J,inst,v,w,h₁,(fun j => mem_image_of_mem v (mem_univ _)),?_,hw,ht,?_⟩
  · rwa [card_univ]
  · rwa [h₂]
  simp only [hu]
  exact he

end LogRank.SpanList
