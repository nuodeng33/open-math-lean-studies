module

public import TensorFrontiers.TR10.Cubic.Normalize.Kernel
public import TensorFrontiers.TR10.Cubic.Normalize.Orientation
public import TensorFrontiers.TR10.Cubic.Local.Chart

/-! Deriving the symmetric exclusion charts from finite tetrahedral checks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ} {c A : κ → ℂ}
    {i : α} {S : Finset κ} {N B : Finset α}

/-- Local finite checks. At a distinguished vertex, B may consist of the
ordinary neighbors and A of the corresponding coefficient row. At an
ordinary vertex one may take all coordinates and the zero variation. -/
structure Patch (p : κ → α → ℂ) (c : κ → ℂ) (i : α) (A : κ → ℂ)
    (S : Finset κ) (N B : Finset α) : Prop where
  support : ∀ t, t ∈ S ↔ p t i ≠ 0
  star : Region p S N
  outside : Region p Sᶜ (univ.erase i)
  omitted : (N \ B).card ≤ 3
  size : S.card + 6 ≤ 2 * N.card
  budget : Budget p S N
  external : External p N
  defect : Defect p c A S N

def makeChart (ht : Tetra p V) (hc : ∀ t, c t ≠ 0)
    (hbal : Balanced p c) (he : SquareExact p c)
    (h : Patch p c i A S N B) : Local.Chart p c i A where
  S := S
  B := B
  support := h.support
  maximal := maximal_of_rank (ht.cubic hbal) hc h.support
    (h.star.enough ht h.omitted h.size)
  kernel := fun _ hy => kernel ht he h.star h.outside h.support h.budget
    h.external h.defect hy

omit [DecidableEq κ] [DecidableEq α] in
theorem embed_eval (p : κ → α → ℂ) (x : α → ℂ) (t : κ) :
    embed p t ⬝ᵥ Sum.elim x (fun _ => 0) = p t ⬝ᵥ x := by
  simp [embed, dotProduct, Fintype.sum_sum_type]

/-- Adjoining the auxiliary coordinates changes neither the star labels
nor the interpolation equations used in the local proof. -/
def liftChart (L : Local.Chart p c i A) :
    Local.Chart (embed p) c (.inl i) A where
  S := L.S
  B := L.B.image Sum.inl
  support := L.support
  maximal := by
    intro y hy
    have he (j : α) (hj : j ∈ L.B) :
        (∑ t ∈ L.S, c t * p t i * p t j * y t) = 0 :=
      hy (.inl j) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    obtain ⟨a, ha⟩ := L.maximal y he
    refine ⟨Sum.elim a (fun _ => 0), fun t ht => ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ heq => Sum.inl.inj heq)]
    exact ha _ ht
  kernel := by
    intro y hy
    have ho : NullOutside p c y L.S := by
      intro x z hx hz
      have he := hy (Sum.elim x (fun _ => 0)) (Sum.elim z (fun _ => 0))
        (fun t ht => (embed_eval p x t).trans (hx t ht))
        (fun t ht => (embed_eval p z t).trans (hz t ht))
      simpa only [embed_eval] using he
    obtain ⟨b, v, hv⟩ := L.kernel y ho
    refine ⟨b, Sum.elim v (fun _ => 0), fun t ht => ?_⟩
    rw [embed_eval, hv t ht]

def extendedChart (ht : Tetra p V) (hc : ∀ t, c t ≠ 0)
    (hbal : Balanced p c) (he : SquareExact p c)
    (h : Patch p c i A S N B) :
    Local.Chart (embed p) c (.inl i) A :=
  liftChart (makeChart ht hc hbal he h)

end TensorFrontiers.TR10.Cubic.Normalize
