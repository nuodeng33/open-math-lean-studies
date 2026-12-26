module

public import TensorFrontiers.TR10.Cubic.Normalize.Closed
import Mathlib.Tactic.LinearCombination

/-! The dual-graph cochain test implies exactness of the space of square relations. -/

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

theorem Wheel.closed (W : Wheel p i j) (ht : Tetra p V) (hr : Region p univ univ)
    (hc : ∀ t, c t ≠ 0) (he : cubes c p = 0)
    (hy : y ∈ LinearMap.ker (squareMap p c)) (h : Glue p z D)
    (heval : ∀ t, p t ⬝ᵥ z t = y t) :
    W.around D = 0 := by
  have hK : ({i,j} : Finset α).card ≤ 3 := by rw [Finset.card_pair W.distinct]; decide
  choose a ha hb using fun t => interpolate_three ht (z t) {i,j} hK
  let u (t : κ) := z t - a t
  let E (f g : κ) := D f g - (a f - a g)
  have hu (t : κ) : p t ⬝ᵥ u t = y t := by
    rw [show u t = z t - a t from rfl, dotProduct_sub, heval, ha t t, sub_zero]
  have hg : Glue p u E := by
    refine ⟨fun f g => (h.kills f g).sub ((ha f).sub (ha g)), ?_⟩
    intro f g hfg l hl
    simp only [E, u, Pi.sub_apply, h.face f g hfg l hl]
    abel
  have hz (t : κ) : u t i = 0 ∧ u t j = 0 := by
    simp only [u, Pi.sub_apply, hb t i (by simp), hb t j (by simp), sub_self, and_self]
  have hm := W.closed_zero ht hr hc he hy hg hu hz
  have hh : W.around E = W.around D := by
    unfold Wheel.around E
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp W.prev (fun t => a t.val), sub_self, sub_zero]
  exact hh.symm.trans hm

/-- Vanishing H¹ of the dual face complex, in finite cochain form. The
test uses all oriented edge links of the given support data. -/
def DualExact (p : κ → α → ℂ) : Prop :=
  ∀ b : κ → κ → ℂ, (∀ f g, Panel p f g → b f g + b g f = 0) →
    (∀ i j (W : Wheel p i j), ∑ t : ↥(edge p i j), b t (W.prev t) = 0) →
    ∃ a : κ → ℂ, ∀ f g, Panel p f g → b f g = a f - a g

/-- The only path requirements are connected tetrahedron stars and
connectedness of the dual graph. -/
structure DualData (p : κ → α → ℂ) : Prop where
  all : Region p univ univ
  joined : ∀ f g, Relation.ReflTransGen (Panel p) f g
  star : ∀ i f g, p f i ≠ 0 → p g i ≠ 0 →
    Relation.ReflTransGen (fun u v => Panel p u v ∧ p u i ≠ 0 ∧ p v i ≠ 0) f g
  closed : DualExact p

omit [DecidableEq κ] in
theorem Glue.potentials (h : Glue p z D) (ht : Tetra p V) (hd : DualData p)
    (hcycle : ∀ i j (W : Wheel p i j), W.around D = 0) :
    ∃ A : κ → α → ℂ, (∀ f, Kills p (A f)) ∧
      ∀ f g, Panel p f g → D f g = A f - A g := by
  have hc (l : α) : ∃ a : κ → ℂ, ∀ f g, Panel p f g → D f g l = a f - a g := by
    apply hd.closed (fun f g => D f g l)
    · intro f g he
      exact congrFun (h.alternating ht hd.all he) l
    intro i j W
    have hh := congrFun (hcycle i j W) l
    simpa only [Wheel.around, Finset.sum_apply, Pi.zero_apply] using hh
  choose a ha using hc
  obtain ⟨b, _⟩ := hd.all.active
  let A : κ → α → ℂ := fun f l => a l f - a l b
  have hA (f g : κ) (hfg : Panel p f g) : D f g = A f - A g := by
    funext l
    simp only [A, Pi.sub_apply, ha l f g hfg]
    abel
  refine ⟨A, fun f => ?_, hA⟩
  induction hd.joined b f with
  | refl =>
    rw [show A b = 0 by funext l; simp [A]]
    exact fun t => dotProduct_zero _
  | @tail g f _ hgf ih =>
    have hk := ih.sub (h.kills g f)
    rwa [hA g f hgf, sub_sub_cancel] at hk

omit [DecidableEq κ] in
theorem Glue.splice (h : Glue p z D) (hd : DualData p)
    {A : κ → α → ℂ} (ha : ∀ f, Kills p (A f))
    (he : ∀ f g, Panel p f g → D f g = A f - A g) :
    ∃ x : α → ℂ, ∀ f, p f ⬝ᵥ x = p f ⬝ᵥ z f := by
  choose t ht using fun i => (hd.all.cover i).mp (mem_univ i)
  let x : α → ℂ := fun i => z (t i) i - A (t i) i
  have same (i : α) (f : κ) (hf : p f i ≠ 0) : x i = z f i - A f i := by
    have hpath := hd.star i (t i) f (ht i).2 hf
    clear hf
    induction hpath with
    | refl => rfl
    | @tail g f _ hed ih =>
      have hm := h.face g f hed.1 i (Finset.mem_inter.mpr
        ⟨in_supp.mpr hed.2.1, in_supp.mpr hed.2.2⟩)
      rw [he _ _ hed.1, Pi.sub_apply] at hm
      rw [ih]
      linear_combination -hm
  refine ⟨x, fun f => ?_⟩
  calc
    _ = p f ⬝ᵥ (z f - A f) := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hf : p f i = 0
      · simp [hf]
      rw [same i f hf, Pi.sub_apply]
    _ = _ := by rw [dotProduct_sub, ha f f, sub_zero]

theorem square_exact (ht : Tetra p V) (hd : DualData p)
    (hc : ∀ t, c t ≠ 0) (hb : Balanced p c) : SquareExact p c := by
  intro u hu
  choose i hi using fun f => Function.ne_iff.mp (ht.nonzero f)
  let z : κ → α → ℂ := fun f => Pi.single (i f) (u f / p f (i f))
  have hz (f : κ) : p f ⬝ᵥ z f = u f := by
    rw [show z f = _ from rfl, dotProduct_single, mul_comm, div_mul_cancel₀ _ (hi f)]
  obtain ⟨D, hD⟩ := glue_exists ht z
  obtain ⟨A, ha, he⟩ := hD.potentials ht hd
    (fun _ _ W => W.closed ht hd.all hc (ht.cubic hb) hu hD hz)
  obtain ⟨x, hx⟩ := hD.splice hd ha he
  exact ⟨x, funext fun f => (hx f).trans (hz f)⟩

end TensorFrontiers.TR10.Cubic.Normalize
