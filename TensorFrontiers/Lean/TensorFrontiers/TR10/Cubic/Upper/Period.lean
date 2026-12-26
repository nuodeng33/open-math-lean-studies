module

public import TensorFrontiers.TR10.Cubic.Upper.Assemble
public import TensorFrontiers.TR10.Cubic.Upper.Tetra

/-! The first variation is symmetric, with trace on a missing triangle read from a seam. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type} [Fintype κ] {p A B : κ → α → ℂ} {c : κ → ℂ}

variable [Fintype α]

theorem HasModels.first (h : HasModels α c (jets p A B 0)) (i j k : α) :
    tri c A p p i j k + zeta * tri c p A p i j k + eta * tri c p p A i j k = 0 := by
  have he := congrFun (defect_of_models h i j k) 1
  rw [← show (∑ u, c u • defect (jets p A B 0 u i) (jets p A B 0 u j)
    (jets p A B 0 u k)) 1 = 0 from he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tri, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp [defect, rotate, prod3, turn, convolution, jets, pack]
  ring

theorem HasModels.swap (h : HasModels α c (jets p A B 0)) (i j k : α) :
    tri c A p p i j k = tri c p A p i j k := by
  have he := h.first j i k
  have h₁ : tri c A p p j i k = tri c p A p i j k := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : tri c p A p j i k = tri c A p p i j k := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₃ : tri c p p A j i k = tri c p p A i j k := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h₁,h₂,h₃] at he
  have hn : 1 - zeta ≠ 0 := by
    intro hz
    have hu := zeta_sq
    unfold eta at hu
    rw [← sub_eq_zero.mp hz] at hu
    norm_num at hu
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (1 - zeta) * (tri c A p p i j k - tri c p A p i j k) = 0
    from ?_)).resolve_left hn
  linear_combination h.first i j k - he

theorem HasModels.trace_eq (h : HasModels α c (jets p A B 0)) (i j k : α) :
    (∑ t, c t * (A t i * p t j * p t k + p t i * A t j * p t k + p t i * p t j * A t k)) =
        3 * tri c A p p i j k := by
  have he : tri c p p A i j k = tri c A p p i j k := by
    calc
      _ = tri c p A p i k j := Finset.sum_congr rfl fun _ _ => by ring
      _ = tri c A p p i k j := (h.swap i k j).symm
      _ = _ := Finset.sum_congr rfl fun _ _ => by ring
  calc
    _ = tri c A p p i j k + tri c p A p i j k + tri c p p A i j k := by
      simp only [tri, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by rw [he, ← h.swap i j k]; ring

variable [Fintype γ] {tag : α → Option γ} {P : γ → α → α → ℂ}
    {h w : γ → κ → α → ℂ}

/-- The two ordinary endpoints of each tetrahedron along the edge opposite i.
The factor D is the signed volume of the three component columns. -/
structure Seam (p : κ → α → ℂ) (c : κ → ℂ) (tag : α → Option γ) (P : γ → α → α → ℂ)
    (a : γ) (i j k : α) (E : Finset κ) (left right : κ → α) (D : ℂ) : Prop where
  support : ∀ u, u ∈ E ↔ p u j ≠ 0 ∧ p u k ≠ 0
  distinct : ∀ u ∈ E, left u ≠ right u
  covers : ∀ u ∈ E, ∀ v, p u v ≠ 0 → tag v = some a ∨ v = left u ∨ v = right u
  weight : ∀ u ∈ E, c u * p u j * p u k * p u (left u) * p u (right u) = 1
  first : ∀ u ∈ E, D * P a i (left u) = p u (right u)
  last : ∀ u ∈ E, D * P a i (right u) = -p u (left u)

variable {a : γ} {i j k : α} {E : Finset κ} {left right : κ → α} {D : ℂ}

theorem Primitives.period (H : Primitives p tag P h w) (hj : tag j = some a)
    (hs : Seam p c tag P a i j k E left right D) :
    D * tri c (variation P p h) p p i j k =
        ∑ u ∈ E, (h a u (left u) - h a u (right u)) := by
  unfold tri
  rw [Finset.mul_sum]
  have hzero (u : κ) (hu : u ∉ E) : p u j = 0 ∨ p u k = 0 := by
    by_contra! hz
    exact hu ((hs.support u).mpr hz)
  rw [← Finset.sum_subset (Finset.subset_univ E) (by
      intro u _ hu
      rcases hzero u hu with hj'|hk' <;> simp [*])]
  apply Finset.sum_congr rfl
  intro u hu
  have hvar := (variation_single (H.special j a hj) ((hs.support u).mp hu).1 i P).1
  let T (v : α) := p u v * (P a i v * h a u v)
  have htwo : (∑ v, T v) = T (left u) + T (right u) := by
    rw [← Finset.sum_pair (hs.distinct u hu)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    by_cases hV : p u v = 0
    · simp [T,hV]
    rcases hs.covers u hu v hV with h₁|h₁|h₁
    · simp [T,H.killed a i v h₁]
    · exact False.elim (hv (by simp [h₁]))
    · exact False.elim (hv (by simp [h₁]))
  rw [hvar, htwo]
  unfold T
  calc
    _ = (c u * p u j * p u k * p u (left u) *
        (D * P a i (left u)) * h a u (left u)) +
        (c u * p u j * p u k * (D * P a i (right u)) * p u (right u) *
          h a u (right u)) := by ring
    _ = _ := by rw [hs.first u hu,hs.last u hu,mul_neg, neg_mul, neg_mul, hs.weight u hu]; ring

theorem Primitives.trace_ne (H : Primitives p tag P h w) (hc : cubes c p = 0)
    (hj : tag j = some a) (hs : Seam p c tag P a i j k E left right D)
    (hp : (∑ u ∈ E, (h a u (left u) - h a u (right u))) ≠ 0) :
    let A := variation P p h
    (∑ t, c t * (A t i * p t j * p t k + p t i * A t j * p t k + p t i * p t j * A t k)) ≠ 0 := by
  rw [← H.period hj hs] at hp
  change (∑ t, c t * (variation P p h t i * p t j * p t k +
    p t i * variation P p h t j * p t k + p t i * p t j * variation P p h t k)) ≠ 0
  rw [HasModels.trace_eq (H.models hc)]
  exact mul_ne_zero (by norm_num) (right_ne_zero_of_mul hp)

end TensorFrontiers.TR10.Cubic.Upper
