module

public import TensorFrontiers.TR10.Cubic.Upper.Ring

/-! Signed minors in oriented order imply the vector-balance and volume inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ : Type}

def minors (θ : α → Vec) (F : Fin 4 → α) : Fin 4 → ℂ :=
  ![vol (θ (F 1)) (θ (F 2)) (θ (F 3)),
    -vol (θ (F 0)) (θ (F 2)) (θ (F 3)),
    vol (θ (F 0)) (θ (F 1)) (θ (F 3)),
    -vol (θ (F 0)) (θ (F 1)) (θ (F 2))]

structure Circuits (θ : α → Vec) (F : κ → Fin 4 → α) (p : κ → α → ℂ) (c : κ → ℂ) : Prop where
  distinct : ∀ u, Function.Injective (F u)
  zero : ∀ u v, v ∉ Set.range (F u) → p u v = 0
  signed : ∀ u i, p u (F u i) = minors θ (F u) i
  inverse : ∀ u, c u * (∏ i, p u (F u i)) = 1

variable {θ : α → Vec} {F : κ → Fin 4 → α} {p : κ → α → ℂ} {c : κ → ℂ}

theorem Circuits.oriented (H : Circuits θ F p c) : Oriented θ F p c := by
  refine ⟨H.distinct,H.zero,?_⟩
  intro u
  have ha := H.inverse u
  rw [Fin.prod_univ_four,H.signed u 0] at ha
  change c u * (vol (θ (F u 1)) (θ (F u 2)) (θ (F u 3)) * _ * _ * _) = 1 at ha
  rw [← ha]
  ring

theorem Circuits.nonzero (H : Circuits θ F p c) (u : κ) : c u ≠ 0 := by
  intro hv
  have hi := H.inverse u
  simp [hv] at hi

theorem Circuits.incidence (H : Circuits θ F p c) (u : κ) (i : Fin 4) :
    p u (F u i) ≠ 0 := by
  intro hz
  have hzero : (∏ j, p u (F u j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  have hi := H.inverse u
  simp [hzero] at hi

theorem Circuits.balanced [Fintype α] (H : Circuits θ F p c) : Balanced θ p := by
  intro u r
  calc
    _ = ∑ i, p u (F u i) * θ (F u i) r := by
      symm
      apply Fintype.sum_of_injective (F u) (H.distinct u)
      · intro v hv
        rw [H.zero u v hv,zero_mul]
      intro i
      rfl
    _ = 0 := by
      simp only [H.signed,Fin.sum_univ_four]
      fin_cases r <;> simp [minors,vol] <;> ring

end TensorFrontiers.TR10.Cubic.Upper
