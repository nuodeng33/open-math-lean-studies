module

public import TensorFrontiers.TR10.Cubic.Normalize.Tetra
import Mathlib.Tactic.LinearCombination

/-! Three-index face cancellation extends to all entries, and adjacent faces identify all weight ratios. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
  {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ} {c : κ → ℂ}

/-- A face detected by three coordinates which are simultaneously nonzero
on the first label and never simultaneously nonzero on any third label. -/
def Adj (p : κ → α → ℂ) (f g : κ) : Prop :=
  f ≠ g ∧ ∃ i j k, p f i * p f j * p f k ≠ 0 ∧
    ∀ t, t ≠ f → t ≠ g → p t i * p t j * p t k = 0

def Connected (p : κ → α → ℂ) : Prop :=
  ∀ f g, Relation.ReflTransGen (Adj p) f g

def Balanced (p : κ → α → ℂ) (c : κ → ℂ) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → cubes c p i j k = 0

omit [DecidableEq κ] [DecidableEq α] in
theorem Tetra.slice (h : Tetra p V) (c : κ → ℂ) (i j : α) : cubes c p i j ∈ V := by
  have he : cubes c p i j = ∑ t, (c t * p t i * p t j) • p t := by
    funext k
    simp only [cubes, tri, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact V.sum_mem fun t _ => V.smul_mem _ (h.inside t)

omit [DecidableEq κ] in
theorem Tetra.cubic (h : Tetra p V) (hb : Balanced p c) : cubes c p = 0 := by
  have hpair (i j : α) (hij : i ≠ j) : cubes c p i j = 0 := by
    by_contra hn
    have hh := h.minimum _ (h.slice c i j) hn
    have hsub : supp (cubes c p i j) ⊆ {i, j} := by
      intro k hk
      by_contra he
      have hi : i ≠ k := fun e => he (by simp [e])
      have hj : j ≠ k := fun e => he (by simp [e])
      exact in_supp.mp hk (hb i j k hij hj hi)
    have he := Finset.card_le_card hsub
    rw [card_pair hij] at he
    omega
  funext i j
  by_cases hn : i ≠ j
  · exact hpair _ _ hn
  have he : i = j := not_not.mp hn
  subst j
  by_contra hne
  have ht : cubes c p i i ≠ 0 := hne
  have hh := h.minimum _ (h.slice c i i) ht
  have hsub : supp (cubes c p i i) ⊆ {i} := by
    intro k hk
    rw [Finset.mem_singleton]
    by_contra he
    have hz : cubes c p i k i = 0 := congrFun (hpair _ _ (Ne.symm he)) i
    apply in_supp.mp hk
    rw [← hz]
    simp only [cubes, tri]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  have hu := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hu
  omega

omit [DecidableEq α] [Fintype α] in
theorem relation_quotient (hc : ∀ t, c t ≠ 0) (he : cubes c p = 0)
    {w : κ → ℂ} (hw : cubes w p = 0) {f g : κ} (ha : Adj p f g) :
    w f / c f = w g / c g := by
  obtain ⟨hne, i, j, k, h0, hrest⟩ := ha
  let z := fun t => p t i * p t j * p t k
  have hsum (u : κ → ℂ) (hu : cubes u p = 0) : u f * z f + u g * z g = 0 := by
    have heq : ∑ t, u t * z t = 0 := by
      have hs : cubes u p i j k = 0 := by rw [hu]; rfl
      simpa only [cubes, tri, z, mul_assoc] using hs
    rw [← Finset.add_sum_erase _ _ (mem_univ f)] at heq
    rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ g⟩)] at heq
    have hz : (∑ t ∈ (univ.erase f).erase g, u t * z t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      rw [show z t = 0 from hrest _ (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1,
        mul_zero]
    rwa [hz, add_zero] at heq
  apply (div_eq_div_iff (hc f) (hc g)).mpr
  apply mul_right_cancel₀ (show z f ≠ 0 from h0)
  linear_combination c g * hsum w hw - w g * hsum c he

omit [DecidableEq α] [Fintype α] in
theorem connected_unique [Nonempty κ] (hc : ∀ t, c t ≠ 0) (hconn : Connected p)
    (he : cubes c p = 0) {w : κ → ℂ} (hw : cubes w p = 0) : ∃ a : ℂ, w = a • c := by
  obtain ⟨f⟩ := ‹Nonempty κ›
  refine ⟨w f / c f, ?_⟩
  funext g
  have hq : w f / c f = w g / c g := by
    induction hconn f g with
    | refl => rfl
    | tail _ ht ih => exact ih.trans (relation_quotient hc he hw ht)
  rw [hq, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hc g)]

theorem tetra_geometry [Nonempty κ] (h : Tetra p V) (hc : ∀ t, c t ≠ 0)
    (hb : Balanced p c) (hconn : Connected p) : BaseGeometry p c :=
  ⟨hc, h.nonzero, h.separate, h.cubic hb, fun _ hw =>
    connected_unique hc hconn (h.cubic hb) hw, h.points, h.tangent⟩

theorem tetra_rigid [Nonempty κ] (h : Tetra p V) (hc : ∀ t, c t ≠ 0)
    (hb : Balanced p c) (hconn : Connected p) (he : SquareExact p c)
    {H : Cube α} (hH : Supported H p) : Rigid (extend H p) (embed p) c :=
  rigid_extend (tetra_geometry h hc hb hconn) he hH

end TensorFrontiers.TR10.Cubic.Normalize
