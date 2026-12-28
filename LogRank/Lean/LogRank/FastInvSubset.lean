module

public import LogRank.FastInvPoly

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I A : Type} [Fintype I] {N n m : ℕ}

theorem poly_perms (hn : n ≤ N) (F : Tape I n → ℝ) :
    sqMean N (poly F) = ∑ σ : Perm (Fin n), F ⬝ᵥ (fun y => F (y ∘ σ)) := by
  rw [← poly_shuffle,poly_pair hn _ (Match.shuffle_perm F),en,Match.shuffle_pair,
    Match.shuffle_invariant _ (Match.shuffle_perm F)]
  simp only [dotProduct,Match.shuffle,Match.av,Fintype.card_perm,Fintype.card_fin]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hp : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [← mul_sum]
  field_simp

def onTail (e : A ⊕ Fin m ≃ Fin n) (σ : Perm (Fin m)) : Perm (Fin n) :=
  e.permCongr ((Equiv.refl A).sumCongr σ)

theorem tail_left (e : A ⊕ Fin m ≃ Fin n) (σ : Perm (Fin m)) (i : A) :
    onTail e σ (e (.inl i)) = e (.inl i) := by simp [onTail,Equiv.permCongr_apply]

theorem tail_right (e : A ⊕ Fin m ≃ Fin n) (σ : Perm (Fin m)) (i : Fin m) :
    onTail e σ (e (.inr i)) = e (.inr (σ i)) := by simp [onTail,Equiv.permCongr_apply]

theorem tail_inj (e : A ⊕ Fin m ≃ Fin n) : Function.Injective (onTail e) := by
  intro σ τ h
  ext i
  have eq := DFunLike.congr_fun h (e (.inr i))
  rw [tail_right,tail_right] at eq
  exact congrArg Fin.val (Sum.inr.inj (e.injective eq))

omit [Fintype I] in
theorem blend_tail (e : A ⊕ Fin m ≃ Fin n) (σ : Perm (Fin m)) (x : A → I)
    (y : Tape I m) : blend e (x,y) ∘ onTail e σ = blend e (x,y ∘ σ) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i <;> simp [tail_left,tail_right]

theorem sub_perms [Fintype A] [DecidableEq A] (hn : n ≤ N) (hm : m ≤ N) (F : Tape I n → ℝ)
    (hp : ∀ σ : Perm (Fin n), 0 ≤ F ⬝ᵥ (fun y => F (y ∘ σ)))
    (e : A ⊕ Fin m ≃ Fin n) :
    (∑ x : A → I, sqMean N (poly (fun y => F (blend e (x,y))))) ≤ sqMean N (poly F) := by
  let q := fun σ : Perm (Fin n) => F ⬝ᵥ (fun y => F (y ∘ σ))
  have hl : (∑ σ : Perm (Fin m), q (onTail e σ)) ≤ ∑ σ, q σ := by
    rw [← sum_image (f := q) (tail_inj e).injOn]
    exact sum_le_univ_sum_of_nonneg hp
  rw [poly_perms hn]
  apply le_trans _ hl
  simp only [poly_perms hm]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun σ _ => ?_)
  unfold q
  conv_rhs => rw [dotProduct,
    ← Equiv.sum_comp (blend (I := I) e)
      (fun y => F y * F (y ∘ onTail e σ)),Fintype.sum_prod_type]
  simp only [dotProduct,blend_tail]

theorem poly_prod (e : Fin n ⊕ Fin m ≃ Fin (n+m))
    (F : Tape I n → ℝ) (G : Tape I m → ℝ) (g : I → ℂ) :
    poly (fun y => F (y ∘ e ∘ Sum.inl) * G (y ∘ e ∘ Sum.inr)) g = poly F g * poly G g := by
  rw [poly,poly,poly,← Equiv.sum_comp (blend (I := I) e)
    (fun y => ((F (y ∘ e ∘ Sum.inl) * G (y ∘ e ∘ Sum.inr):ℝ):ℂ) * mono y g),
    Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hl : blend e (x,y) ∘ e ∘ Sum.inl = x := funext fun i => blend_left e x y i
  have hr : blend e (x,y) ∘ e ∘ Sum.inr = y := funext fun i => blend_right e x y i
  rw [hl,hr,mono,← Equiv.prod_comp e (fun i => g (blend e (x,y) i)),Fintype.prod_sum_type]
  simp only [blend_left,blend_right,Complex.ofReal_mul,mono]
  ring

end LogRank.Square.Fast
