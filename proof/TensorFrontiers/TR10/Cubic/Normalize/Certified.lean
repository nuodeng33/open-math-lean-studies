module

public import TensorFrontiers.TR10.Cubic.Normalize.WheelCheck

/-! Finite verification of all the topological hypotheses and the cochain elimination. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {κ δ γ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {V : Submodule ℂ (α → ℂ)} {F : κ → Fin 4 → α}
    {G : Graph κ δ γ} {C : Plan κ δ γ} {D : Atlas κ δ γ α} {inc : α → List κ}
    {i j : α}

omit [Fintype κ] [DecidableEq κ] [Fintype α] in
theorem checked_pair (hp : Recorded p F) (hpair : ∀ t a b, pairOk D F t a b = true)
    (hij : i ≠ j) (h : shares p i j) :
    ∃ r, D.primal r = (i,j) ∨ D.primal r = (j,i) := by
  obtain ⟨t,hi,hj⟩ := h
  obtain ⟨a,rfl⟩ := (hp t i).mp hi
  obtain ⟨b,rfl⟩ := (hp t j).mp hj
  have hab : a ≠ b := fun he => hij (congrArg (F t) he)
  simp only [pairOk,decide_eq_true_eq] at hpair
  rcases lt_or_gt_of_ne hab with hlt|hgt
  · exact ⟨D.pairs t a b,(hpair t a b).resolve_left (not_le_of_gt hlt)⟩
  exact ⟨D.pairs t b a,((hpair t b a).resolve_left (not_le_of_gt hgt)).symm⟩

theorem checked_wheel (ht : Tetra p V) (hp : Recorded p F) (h2 : TwoSided p)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (he : ∀ e, edgeOk G F e = true) (htet : ∀ t, tetraOk G C D F t = true)
    (hw : ∀ r, wheelOk G D F inc r = true)
    (i j : α) (hij : i ≠ j) (h : shares p i j) : Nonempty (Wheel p i j) := by
  obtain ⟨r,hr⟩ := checked_pair hp (fun t a => (check_parts htet t a).2) hij h
  obtain ⟨hh,_⟩ := checked_tour ht hp hinc he (hw r)
  rcases hr with hr|hr <;> rw [hr] at hh
  · exact ⟨hh.wheel ht h2⟩
  exact ⟨hh.swap.wheel ht h2⟩

theorem checked_realizes (ht : Tetra p V) (hp : Recorded p F) (h2 : TwoSided p)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (he : ∀ e, edgeOk G F e = true) (htet : ∀ t, tetraOk G C D F t = true)
    (hw : ∀ r, wheelOk G D F inc r = true) :
    Realizes G p := by
  refine ⟨edge_sound ht hp he,
    checked_covers ht hp h2 he (fun t j => (check_parts htet t j).1.1),?_⟩
  intro r
  obtain ⟨hh,hn⟩ := checked_tour ht hp hinc he (hw r)
  refine ⟨_,_,hh.wheel ht h2,hh.equiv,fun t => ?_⟩
  exact Prod.ext rfl ((hn t).trans (hh.wheel_prev ht h2 t).symm)

variable [Fintype δ] [DecidableEq δ]

/-- All remaining finite tests in this theorem are local Booleans on one index.
The graph and auxiliary tables may be arbitrary. Only support agreement, two-sided
triangles and the incidence-list specification enter as non-Boolean hypotheses
besides the given tetrahedral conditions. -/
theorem data_of_checked (G : Graph κ δ γ) (C : Plan κ δ γ) (D : Atlas κ δ γ α)
    (F : κ → Fin 4 → α) (inc : α → List κ)
    {p : κ → α → ℂ} {V : Submodule ℂ (α → ℂ)}
    (ht : Tetra p V)
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (h2 : ∀ K : Finset α, K.card = 3 → (∃ t, K ⊆ supp (p t)) →
      (univ.filter fun u => K ⊆ supp (p u)).card = 2)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (hs : ∀ u, stepOk G C u = true)
    (he : ∀ u, edgeOk G F u = true)
    (htet : ∀ t, tetraOk G C D F t = true)
    (hv : ∀ i, vertexOk D F i = true)
    (hw : ∀ r, wheelOk G D F inc r = true) :
    DualData p ∧ Paired p ∧ Connected p := by
  have hr := checked_realizes ht hp h2 hinc he htet hw
  have hd : DualExact p := dual_exact hr (C := C) (decide_eq_true hs)
  exact ⟨⟨checked_region ht hp he htet hv, checked_joined ht hp he htet,
    checked_star ht hp he htet, hd⟩,
    ⟨checked_opposite ht hp h2 he (fun t j => (check_parts htet t j).1.1),
      checked_wheel ht hp h2 hinc he htet hw⟩,
    checked_connected ht hp h2 he htet⟩

end TensorFrontiers.TR10.Cubic.Normalize.Sparse
