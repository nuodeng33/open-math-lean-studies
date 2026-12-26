module

public import TensorFrontiers.TR10.Cubic.Normalize.Blocks

/-! A rank-one-square certificate on the original coordinates suffices for the extended cubic. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] {H : Cube α} {p : κ → α → ℂ} {c : κ → ℂ}

/-- Intrinsic data before adjoining the auxiliary coordinates. -/
structure BaseGeometry (p : κ → α → ℂ) (c : κ → ℂ) : Prop where
  weighted : ∀ t, c t ≠ 0
  nonzero : ∀ t, p t ≠ 0
  separate : ∀ f t, f ≠ t → ∃ i, p f i ≠ 0 ∧ p t i = 0
  relation : cubes c p = 0
  unique : ∀ w : κ → ℂ, cubes w p = 0 → ∃ a : ℂ, w = a • c
  points : ∀ v : α → ℂ, v ≠ 0 → sq v ∈ squares p → ∃ t, ∃ a : ℂ, v = a • p t
  tangent : ∀ t (v : α → ℂ), (fun i j => p t i * v j + v i * p t j) ∈ squares p →
    ∃ a : ℂ, v = a • p t

omit [Fintype κ] [DecidableEq κ] [Fintype α] in
theorem extra_eq {v : α ⊕ κ → ℂ} (hv : ∀ t, v (.inr t) = 0)
    {f : κ} {a : ℂ} (he : (fun i => v (.inl i)) = a • p f) :
    v = a • embed p f := by
  funext i
  cases i with
  | inl i => exact congrFun he i
  | inr t => simp [embed, hv]

omit [DecidableEq κ] in
theorem extend_points (g : BaseGeometry p c) (hH : Supported H p)
    (v : α ⊕ κ → ℂ) (hv : v ≠ 0) (hs : sq v ∈ space H p) :
    ∃ t, ∃ a : ℂ, v = a • embed p t := by
  obtain ⟨_, _, hYY, _⟩ := blocks hs
  have he (t : κ) : v (.inr t) = 0 := by
    have ht : v (.inr t) * v (.inr t) = 0 := hYY t t
    exact (mul_eq_zero.mp ht).elim id id
  have hn : (fun i => v (.inl i)) ≠ 0 := by
    intro hh
    apply hv
    funext j
    exact Sum.rec (fun i => congrFun hh i) (fun t => he t) j
  have hl := only_squares g.nonzero hH hs (fun i t => by simp [sq, he])
  obtain ⟨f, a, ha⟩ := g.points _ hn hl
  exact ⟨f, a, extra_eq he ha⟩

omit [DecidableEq κ] in
theorem extend_tangent (g : BaseGeometry p c) (hH : Supported H p)
    (f : κ) (v : α ⊕ κ → ℂ)
    (hs : (fun i j => embed p f i * v j + v i * embed p f j) ∈ space H p) :
    ∃ a : ℂ, v = a • embed p f := by
  obtain ⟨x, hx, _⟩ := blocks hs
  have he : ∀ t, v (.inr t) = 0 := by
    apply tangent_extra g.nonzero g.separate g.weighted g.relation f x (fun t => v (.inr t))
    intro i t
    simpa [embed] using hx i t
  have hl := only_squares g.nonzero hH hs (fun i t => by simp [embed, he])
  obtain ⟨a, ha⟩ := g.tangent f (fun i => v (.inl i)) hl
  exact ⟨a, extra_eq he ha⟩

theorem rigid_extend [Nonempty κ] (g : BaseGeometry p c) (he : SquareExact p c)
    (hH : Supported H p) : Rigid (extend H p) (embed p) c := by
  refine ⟨full_extend H p c he g.nonzero, ?_, extend_points g hH, extend_tangent g hH, ?_, ?_⟩
  · intro t hzero
    exact g.nonzero t (funext fun i => congrFun hzero (.inl i))
  · intro w hw
    apply g.unique
    funext i j k
    exact congrFun (congrFun (congrFun hw (.inl i)) (.inl j)) (.inl k)
  intro w hw
  obtain ⟨t⟩ := ‹Nonempty κ›
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (g.nonzero t)
  have hh := congrFun (congrFun (congrFun hw (.inr t)) (.inl i)) (.inl i)
  simp only [cubes, tri, embed, Sum.elim_inr, mul_zero, zero_mul,
    sum_const_zero, extend] at hh
  exact mul_ne_zero hi hi hh.symm

end TensorFrontiers.TR10.Cubic.Normalize
