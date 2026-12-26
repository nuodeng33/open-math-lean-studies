module

public import TensorFrontiers.TR10.Cubic.Normalize.Wheel
import Mathlib.Tactic.LinearCombination

/-! A quadratic relation gives a closed cochain when two initial entries vanish. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ} {c y : κ → ℂ}
    {i j : α} {z : κ → α → ℂ} {D : κ → κ → α → ℂ}

omit [DecidableEq κ] [Fintype α] [DecidableEq α] in
theorem edge_sum (hy : y ∈ LinearMap.ker (squareMap p c)) (i j : α) :
    ∑ t : ↥(edge p i j), density p c i j t * y t = 0 := by
  have he : squareMap p c y i j = 0 := congrFun (congrFun
    (show squareMap p c y = 0 from hy) i) j
  rw [squareMap_apply] at he
  have hu : ∑ t ∈ edge p i j, density p c i j t * y t = 0 := by
    rw [← he]
    trans ∑ t, density p c i j t * y t
    · apply Finset.sum_subset (subset_univ _)
      intro t _ ht
      by_cases h : p t i = 0
      · simp [density, h]
      have hj : p t j = 0 := not_not.mp fun he => ht (mem_filter.mpr ⟨mem_univ _, h, he⟩)
      simp [density, hj]
    exact Finset.sum_congr rfl fun _ _ => by unfold density; ac_rfl
  rw [← Finset.sum_attach] at hu
  exact hu

namespace Wheel

variable (W : Wheel p i j)

def around (D : κ → κ → α → ℂ) :=
  ∑ t : ↥(edge p i j), D t (W.prev t)

omit [DecidableEq κ] in
theorem adjacent_zero (h : Glue p z D) (hz : ∀ t, z t i = 0 ∧ z t j = 0)
    (t : ↥(edge p i j)) :
    D t (W.prev t) i = 0 ∧ D t (W.prev t) j = 0 := by
  constructor
  · rw [h.face _ _ (W.panel t) i
      (Finset.mem_inter.mpr ⟨in_supp.mpr (in_edge t).1, in_supp.mpr (in_edge (W.prev t)).1⟩),
      (hz _).1, (hz _).1, sub_zero]
  rw [h.face _ _ (W.panel t) j
    (Finset.mem_inter.mpr ⟨in_supp.mpr (in_edge t).2, in_supp.mpr (in_edge (W.prev t)).2⟩),
    (hz _).2, (hz _).2, sub_zero]

theorem sum_extract (he : cubes c p = 0)
    (hy : y ∈ LinearMap.ker (squareMap p c)) (h : Glue p z D)
    (heval : ∀ t, p t ⬝ᵥ z t = y t) (hz : ∀ t, z t i = 0 ∧ z t j = 0) :
    (∑ t : ↥(edge p i j), W.extract c t (D t (W.prev t))) = 0 := by
  let a (t : ↥(edge p i j)) := density p c i j t * p t (W.L t) * z t (W.L t)
  let b (t : ↥(edge p i j)) := density p c i j t * p t (W.R t) * z t (W.R t)
  have hm (t : ↥(edge p i j)) : W.extract c t (D t (W.prev t)) = a t + b (W.prev t) := by
    rw [extract, h.face _ _ (W.panel t) _ (W.shared t)]
    unfold a b
    rw [W.next]
    linear_combination -(z (W.prev t) (W.L t)) * W.balance he t
  have hp (t : ↥(edge p i j)) : a t + b t = density p c i j t * y t := by
    rw [← heval, W.two_term t _ (hz _).1 (hz _).2]
    simp only [a, b, mul_add, mul_assoc]
  simp_rw [hm]
  rw [Finset.sum_add_distrib, Equiv.sum_comp W.prev b, ← Finset.sum_add_distrib]
  simp_rw [hp]
  exact edge_sum hy _ _

theorem closed_zero (ht : Tetra p V) (hr : Region p univ univ)
    (hc : ∀ t, c t ≠ 0) (he : cubes c p = 0)
    (hy : y ∈ LinearMap.ker (squareMap p c)) (h : Glue p z D)
    (heval : ∀ t, p t ⬝ᵥ z t = y t) (hz : ∀ t, z t i = 0 ∧ z t j = 0) :
    W.around D = 0 := by
  have hk : Kills p (W.around D) := by
    intro t
    rw [around, dotProduct_sum]
    exact Finset.sum_eq_zero fun _ _ => h.kills _ _ _
  have hv : W.around D i = 0 ∧ W.around D j = 0 := by
    rw [around, Finset.sum_apply, Finset.sum_apply]
    exact ⟨Finset.sum_eq_zero fun t _ => (W.adjacent_zero h hz t).1,
      Finset.sum_eq_zero fun t _ => (W.adjacent_zero h hz t).2⟩
  have hex : W.extract c W.first (W.around D) = 0 := by
    rw [extract, around, Finset.sum_apply, Finset.mul_sum]
    trans ∑ t : ↥(edge p i j), W.extract c t (D t (W.prev t))
    rotate_left
    · exact W.sum_extract he hy h heval hz
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (W.constant he (h.kills _ _) (W.adjacent_zero h hz t).1
      (W.adjacent_zero h hz t).2 t).symm
  have hl : W.around D (W.L W.first) = 0 := by
    have h1 := in_edge W.first
    have h2 := in_supp.mp (W.left_info W.first).1
    have h3 : density p c i j W.first * p W.first (W.L W.first) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hc _) h1.1) h1.2) h2
    exact (mul_eq_zero.mp hex).resolve_left h3
  let K : Finset α := {W.L W.first,i,j}
  have heK : K.card = 3 := by
    have hne : W.L W.first ∉ ({i,j} : Finset α) := by
      simp [(W.left_info W.first).2.1, (W.left_info W.first).2.2]
    rw [show K = _ from rfl, Finset.card_insert_of_notMem hne, card_pair W.distinct]
  refine kills_zero ht hr hk heK (f := W.first.val) ?_ ?_
  · intro u hu
    rcases Finset.mem_insert.mp hu with he'|hu'
    · rw [he']; exact (W.left_info W.first).1
    rcases Finset.mem_insert.mp hu' with he'|hu''
    · rw [he']; exact in_supp.mpr (in_edge W.first).1
    rw [Finset.mem_singleton.mp hu'']; exact in_supp.mpr (in_edge W.first).2
  intro u hu
  rcases Finset.mem_insert.mp hu with he'|hu'
  · rwa [he']
  rcases Finset.mem_insert.mp hu' with he'|hu''
  · rw [he']; exact hv.1
  rw [Finset.mem_singleton.mp hu'']; exact hv.2

end Wheel

end TensorFrontiers.TR10.Cubic.Normalize
