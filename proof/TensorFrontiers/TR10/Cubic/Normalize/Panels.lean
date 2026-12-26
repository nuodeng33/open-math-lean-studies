module

public import TensorFrontiers.TR10.Cubic.Normalize.Chart

/-! Three-coordinate interpolation along shared faces in the dual graph. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ} {c : κ → ℂ}
    {f g : κ}

def Panel (p : κ → α → ℂ) (f g : κ) : Prop :=
  (supp (p f) ∩ supp (p g)).card = 3

def Kills (p : κ → α → ℂ) (x : α → ℂ) : Prop := ∀ t, p t ⬝ᵥ x = 0

omit [Fintype κ] [DecidableEq κ] [DecidableEq α] in
theorem Kills.sub {x y : α → ℂ} (hx : Kills p x) (hy : Kills p y) : Kills p (x - y) :=
  fun t => by rw [dotProduct_sub, hx t, hy t, sub_self]

omit [Fintype κ] [DecidableEq κ] [DecidableEq α] in
theorem Kills.add {x y : α → ℂ} (hx : Kills p x) (hy : Kills p y) : Kills p (x + y) :=
  fun t => by rw [dotProduct_add, hx t, hy t, add_zero]

omit [Fintype κ] [DecidableEq κ] in
theorem Panel.symm (e : Panel p f g) : Panel p g f := by
  unfold Panel at *
  rwa [Finset.inter_comm]

omit [Fintype κ] [DecidableEq κ] in
theorem interpolate_three (ht : Tetra p V) (x : α → ℂ) (K : Finset α) (hk : K.card ≤ 3) :
    ∃ y : α → ℂ, Kills p y ∧ ∀ i ∈ K, y i = x i := by
  obtain ⟨u, hu, he⟩ := ht.clear K hk x
  refine ⟨x-u, fun t => ?_, fun i hi => ?_⟩
  · rw [dotProduct_sub, he _ (ht.inside t), sub_self]
  rw [Pi.sub_apply, hu i hi, sub_zero]

omit [DecidableEq κ] in
theorem kills_zero (ht : Tetra p V) (hr : Region p univ univ)
    {y : α → ℂ} (hy : Kills p y) {K : Finset α} (hk : K.card = 3)
    (hf : K ⊆ supp (p f)) (hz : ∀ i ∈ K, y i = 0) :
    y = 0 := by
  have hs : ∀ i ∈ supp (p f), y i = 0 := by
    apply force_last le_rfl _ (hy f) hz
    rw [Finset.card_sdiff_of_subset hf, ht.four, hk]
  have hprop (g : κ) : ∀ i ∈ supp (p g), y i = 0 := by
    have hw := hr.paths f (mem_univ _) g (mem_univ _)
    induction hw with
    | refl => exact hs
    | tail _ he ih => exact force_last le_rfl he.2 (hy _) ih
  funext i
  obtain ⟨g, _, hi⟩ := (hr.cover i).mp (mem_univ _)
  exact hprop g i (in_supp.mpr hi)

structure Glue (p : κ → α → ℂ) (z : κ → α → ℂ) (D : κ → κ → α → ℂ) : Prop where
  kills : ∀ f g, Kills p (D f g)
  face : ∀ f g, Panel p f g → ∀ i ∈ supp (p f) ∩ supp (p g),
    D f g i = z f i - z g i

omit [Fintype κ] [DecidableEq κ] in
theorem glue_exists (ht : Tetra p V) (z : κ → α → ℂ) :
    ∃ D, Glue p z D := by
  have hh (f g : κ) : ∃ y, Kills p y ∧
      (Panel p f g → ∀ i ∈ supp (p f) ∩ supp (p g), y i = z f i - z g i) := by
    by_cases he : Panel p f g
    · obtain ⟨y, hy, hk⟩ := interpolate_three ht (z f - z g)
        (supp (p f) ∩ supp (p g)) (le_of_eq he)
      exact ⟨y,hy, fun _ => hk⟩
    exact ⟨0,fun _ => dotProduct_zero _, fun h => (he h).elim⟩
  choose D hd hk using hh
  exact ⟨D, hd, hk⟩

omit [DecidableEq κ] in
theorem Glue.alternating {D : κ → κ → α → ℂ} {z : κ → α → ℂ}
    (h : Glue p z D) (ht : Tetra p V) (hr : Region p univ univ)
    (he : Panel p f g) : D f g + D g f = 0 := by
  refine kills_zero ht hr ((h.kills f g).add (h.kills g f)) he
    Finset.inter_subset_left ?_
  intro i hi
  rw [Pi.add_apply, h.face f g he i hi, h.face g f he.symm i (by rwa [Finset.inter_comm])]
  abel

end TensorFrontiers.TR10.Cubic.Normalize
