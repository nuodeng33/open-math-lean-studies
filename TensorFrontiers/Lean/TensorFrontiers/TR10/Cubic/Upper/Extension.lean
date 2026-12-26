module

public import TensorFrontiers.TR10.Cubic.Upper.Frame
public import TensorFrontiers.TR10.Cubic.Normalize.Extension

/-! The upper bound in the ambient space with one auxiliary coordinate per label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

open Normalize

variable {α κ : Type} [Fintype κ] {n : ℕ}

def core (c : κ → ℂ) (p A B : κ → α → ℂ) : Cube α :=
  target c p A B 0

def aux (c : κ → ℂ) (t : κ) : α ⊕ κ → ℂ :=
  Sum.elim (fun _ => 0) (fun s => if s = t then (c t)⁻¹ else 0)

theorem target_aux (c : κ → ℂ) (p A B : κ → α → ℂ) (hc : ∀ t, c t ≠ 0) :
    target c (embed p) (embed A) (embed B) (aux c) = extend (core c p A B) p := by
  funext i j k
  cases i <;> cases j <;> cases k
  · rfl
  all_goals
    simp [target, jets, embed, aux, extend, centre, stable, direct, pack,
      ite_mul, mul_ite]
  all_goals field_simp [hc]

theorem defect_of_models [Fintype α] {c : κ → ℂ} {J : κ → α → Jet}
    (h : HasModels α c J) (i j k : α) :
    (∑ u, c u • defect (J u i) (J u j) (J u k)) = 0 := by
  obtain ⟨q,hq,L,hc,hco,hmatch⟩ := h i j k
  rw [← frame_sum hc hco L i j k]
  apply Finset.sum_congr rfl
  intro u _
  rw [(hmatch u).defect_eq]

@[simp] theorem inactive_left (t : ℂ) (y z : Jet) :
    defect (pack 0 0 0 t) y z = 0 := by
  rw [← zero_defect₁ y z]
  apply defect_agree
  · intro i hi
    fin_cases i <;> simp_all [pack]
  · intros; rfl
  · intros; rfl

@[simp] theorem inactive_mid (t : ℂ) (x z : Jet) :
    defect x (pack 0 0 0 t) z = 0 := by
  rw [← zero_defect₂ x z]
  apply defect_agree
  · intros; rfl
  · intro i hi
    fin_cases i <;> simp_all [pack]
  · intros; rfl

@[simp] theorem inactive_right (t : ℂ) (x y : Jet) :
    defect x y (pack 0 0 0 t) = 0 := by
  rw [← zero_defect₃ x y]
  apply defect_agree
  · intros; rfl
  · intros; rfl
  · intro i hi
    fin_cases i <;> simp_all [pack]

theorem border_extend [Fintype α] (e : Fin n ≃ α ⊕ κ) (c : κ → ℂ) (p A B : κ → α → ℂ)
    (hc : ∀ t, c t ≠ 0) (h : HasModels α c (jets p A B 0)) :
    Border (encode e (extend (core c p A B) p)) (Fintype.card κ) ∧
      Symmetric (encode e (extend (core c p A B) p)) := by
  rw [← target_aux c p A B hc]
  refine ⟨border_of_defect e c _ _ _ _ ?_, symmetric_target e c _ _ _ _⟩
  rintro (i|i) (j|j) (k|k)
  · exact defect_of_models h i j k
  all_goals simp [jets, embed]

/-- The third coefficient has no components outside the column span
if all three input families lie in it. -/
theorem core_supported [Fintype α] (c : κ → ℂ) (p A B : κ → α → ℂ)
    (h : ∀ x, (∀ t, p t ⬝ᵥ x = 0) → ∀ t, A t ⬝ᵥ x = 0 ∧ B t ⬝ᵥ x = 0) :
    Supported (core c p A B) p := by
  intro x hx i j
  unfold core target
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  have hp := hx t
  obtain ⟨ha,hb⟩ := h x hx t
  rw [show (∑ u, x u * (c t * centre (jets p A B 0 t u)
      (jets p A B 0 t i) (jets p A B 0 t j))) =
        c t * ((A t ⬝ᵥ x) * A t i * A t j -
          ((B t ⬝ᵥ x) * (A t i * p t j + p t i * A t j) +
           (A t ⬝ᵥ x) * (B t i * p t j + p t i * B t j) +
           (p t ⬝ᵥ x) * (B t i * A t j + A t i * B t j))/2) by
        simp only [dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib,
          div_eq_mul_inv, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp [centre, stable, direct, jets, pack]
        ring]
  simp [ha,hb,hp]

end TensorFrontiers.TR10.Cubic.Upper
