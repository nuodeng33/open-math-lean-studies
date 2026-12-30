import IsoTests

/-! Matching tensors with a designated low degree slot t. -/
namespace Iso
open IsoMukai
variable {I R : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup R] [Module ℤ R]
  (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ) (s d : ℤ)

def starDiagram (t : I) (σ : Matching I) (x : I → L R) : ℤ :=
  (∏ i ∈ edges σ, if i = t then phi B s (x (σ.val i)) (x i)
     else if σ.val i = t then phi B s (x i) (x (σ.val i))
     else pair B (x i) (x (σ.val i))) *
    (∏ i ∈ gaps σ, if i = t then divH 1 d (x i) else divH s d (x i))

def detach (t : I) (σ : Matching I) : Matching I :=
  ⟨fun i => if i = t then t else if σ.val i = t then i else σ.val i, by
    intro i
    by_cases hi : i = t
    · simp [hi]
    by_cases hj : σ.val i = t
    · simp [hi, hj]
    simp [hi, hj]⟩

variable (t : I) (σ : Matching I)
omit [Fintype I]

@[simp] theorem detach_fixed : (detach t σ).val t = t := by
  simp [detach]

@[simp] theorem detach_mate : (detach t σ).val (σ.val t) = σ.val t := by
  by_cases h : σ.val t = t <;> simp [detach,h]

theorem detach_other {i : I} (ht : i ≠ t) (hj : i ≠ σ.val t) :
    (detach t σ).val i = σ.val i := by
  have h : σ.val i ≠ t := fun h => hj (by rw [← h, twice])
  simp [detach, ht, h]

theorem detach_eq (h : σ.val t = t) : detach t σ = σ := by
  apply Subtype.ext
  funext i
  by_cases hi : i = t
  · simp [hi,h]
  exact detach_other t σ hi (h.symm ▸ hi)

end Iso
