import MirrorSigns
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.LinearMap.End

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]


variable {V : Type} [AddCommGroup V] [Module K V]
variable {χ : G →* K} {r : G →* Module.End K V}

omit [CharZero K] in
theorem eigen (sq : ∀ g, χ g * χ g = 1) (r : G →* Module.End K V)
    (v : V) (s : G) :
    r s (avg χ r v) = χ s • avg χ r v := by
  have h := congrArg (fun f : Module.End K V => f v) (shift sq r s)
  exact h

theorem fixed (sq : ∀ g, χ g * χ g = 1) {v : V}
    (h : ∀ s, r s v = χ s • v) : avg χ r v = v := by
  simp only [avg,LinearMap.smul_apply,LinearMap.sum_apply,h,smul_smul,sq,one_smul,
    Finset.sum_const,Finset.card_univ]
  rw [←Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

theorem range_iff (sq : ∀ g, χ g * χ g = 1) (v : V) :
    v ∈ LinearMap.range (avg χ r) ↔ ∀ s, r s v = χ s • v := by
  constructor
  · rintro ⟨w,rfl⟩
    exact eigen sq r w
  · intro h
    exact ⟨v,fixed sq h⟩

omit [CharZero K] in
theorem apply_algebra {a : G →* M} (L : MonoidAlgebra K M →ₗ[K] Module.End K V)
    (hr : ∀ g, L (MonoidAlgebra.of K M (a g)) = r g) :
    L (algebraElement χ a) = avg χ r := by
  simp only [algebraElement,avg,map_smul,map_sum,MonoidHom.comp_apply,hr]


end ProjectSign
