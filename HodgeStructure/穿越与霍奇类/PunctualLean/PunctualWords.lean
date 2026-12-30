import PunctualEnd
import Mathlib.GroupTheory.Perm.Sign

/-! The local sign calculation is done directly on the pairing table.
It does not require the slot permutations to act on a chosen compactification. -/

namespace Punctual

open scoped Matrix

variable {F N L : Type*} [Field F] [Fintype N] [DecidableEq N]

def parity (F : Type*) [Field F] (σ : Equiv.Perm N) : F :=
  ((Equiv.Perm.sign σ : ℤ) : F)

theorem parity_square (σ : Equiv.Perm N) : (parity F σ) ^ 2 = 1 := by
  unfold parity
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem sign_cancel (σ : Equiv.Perm N) (d : ℕ) {x y : F}
    (h : parity F σ ^ (d + 1) * (parity F σ ^ d * y) = x) :
    y = parity F σ * x := by
  rw [← h, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add]
  rw [show d + 1 + 1 + d = 2 * (d + 1) by omega, pow_mul, parity_square, one_pow, one_mul]

/-- Each label is a word of length |N| in an alphabet of the same size.
The table only needs to contain the words in the fibre under study. -/
def LocalPairings (lab : L → N → N) (d : ℕ) (f : L → F) : Prop :=
  ∀ (a b : L) (σ : Equiv.Perm N), lab b = lab a ∘ σ →
    parity F σ ^ (d + 1) * (parity F σ ^ d * f b) = f a

noncomputable def alternating (F : Type*) [Field F] (lab : L → N → N) (a : L) : F := by
  classical
  exact if h : Function.Bijective (lab a) then parity F (Equiv.ofBijective _ h) else 0

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem repeated_zero {lab : L → N → N} {d : ℕ} {f : L → F}
    (h : LocalPairings lab d f) {a : L} (ha : ¬ Function.Bijective (lab a)) :
    f a = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp
    (mt Finite.injective_iff_bijective.mp ha)
  have hs : lab a = lab a ∘ Equiv.swap i j := by
    funext k
    by_cases hi : k = i
    · subst k
      rw [Function.comp_apply, Equiv.swap_apply_left, hij]
    by_cases hj : k = j
    · subst k
      rw [Function.comp_apply, Equiv.swap_apply_right, hij]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hr := sign_cancel _ _ (h a a (Equiv.swap i j) hs)
  rw [parity, Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_mul] at hr
  exact neg_eq_self.mp hr.symm

theorem pairing_line {lab : L → N → N} {d : ℕ} {f : L → F} {e : L}
    (he : lab e = id) (h : LocalPairings lab d f) :
    f = f e • alternating F lab := by
  classical
  funext a
  rw [Pi.smul_apply, smul_eq_mul, alternating]
  split
  · rename_i ha
    rw [mul_comm]
    exact sign_cancel _ _ (h e a (Equiv.ofBijective (lab a) ha) (by rw [he]; rfl))
  · rename_i ha
    rw [mul_zero, repeated_zero h ha]

variable {I U : Type*} [Fintype I] [Fintype L]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]

omit [FiniteDimensional F U] in
/-- A separate value with no permutation words acts trivially on the orbit. -/
theorem other_value {lab : L → N → N} {d : ℕ} {M : Matrix I L F} {J : Matrix I I F}
    {i : U →ₗ[F] (I → F)} {T : Module.End F (I → F)} {c : F}
    (hn : ∀ a, ¬ Function.Bijective (lab a))
    (hT : T - 1 = c • (M * Mᵀ * J).mulVecLin)
    (hP : ∀ x, LocalPairings lab d ((Mᵀ * J).mulVecLin (i x))) :
    ∀ x, T (i x) = i x := by
  intro x
  have hz : (Mᵀ * J).mulVecLin (i x) = 0 := funext fun a => repeated_zero (hP x) (hn a)
  apply sub_eq_zero.mp
  change (T - 1) (i x) = 0
  rw [hT, LinearMap.smul_apply, Matrix.mul_assoc, Matrix.mulVecLin_mul,
    LinearMap.comp_apply, hz, map_zero, smul_zero]

/-- The distinguished value may contain repeated-letter words.
The only alternating vector assumed to lie in the orbit is M d itself. -/
theorem alternating_vanishes {lab : L → N → N} {d : ℕ} {e : L}
    {M : Matrix I L F} {J : Matrix I I F}
    {T : Module.End F (I → F)} {c : F}
    {A B S : Module.End F U} {i : U →ₗ[F] (I → F)}
    {C : Submodule F (I → F)} {v : U}
    (he : lab e = id)
    (ha : IsNilpotent (A - 1)) (hb : IsNilpotent (B - 1))
    (hs : SemisimplePair A B) (hp : A * S = B)
    (hi : Function.Injective i) (ht : ∀ x, T (i x) = i (S x))
    (hC : IsCompl (LinearMap.range i) C) (hTC : Stable T C)
    (hJ : Function.Surjective J.mulVecLin) (hc : c ≠ 0)
    (hT : T - 1 = c • (M * Mᵀ * J).mulVecLin)
    (hv : M.mulVecLin (alternating F lab) = i v)
    (hP : ∀ x, LocalPairings lab d ((Mᵀ * J).mulVecLin (i x))) :
    M.mulVecLin (alternating F lab) = 0 := by
  exact vanishing_relation ha hb hs hp hi ht hC hTC hJ hc hT hv
    (fun x => ⟨_, pairing_line he (hP x)⟩)

end Punctual
