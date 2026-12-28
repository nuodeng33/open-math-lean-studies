module

public import LogRank.MatchSlots

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L : Type} {g : ℕ}

/-- Tensor powers, initially with a fixed matching of positions. -/
def copies (E : Matrix H L ℝ) (g : ℕ) : Tensor H L g :=
  fun z => ∏ i, E (z.1 i) (z.2 i)

def rowPower (E : Matrix H L ℝ) (g : ℕ) : Tensor H L g :=
  fun z => shuffle (fun x => copies E g (x,z.2)) z.1

theorem rowPower_perm (E : Matrix H L ℝ) (x : Fin g → H) (y : Fin g → L)
    (σ : Perm (Fin g)) : rowPower E g (x ∘ σ,y) = rowPower E g (x,y) :=
  shuffle_perm _ x σ

theorem rowPower_col (E : Matrix H L ℝ) (x : Fin g → H) (y : Fin g → L)
    (σ : Perm (Fin g)) : rowPower E g (x,y ∘ σ) = rowPower E g (x,y) := by
  have h : (fun x' => copies E g (x',y ∘ σ)) =
      (fun x' => copies E g (x' ∘ σ.symm,y)) := by
    funext x'
    simpa only [copies, Function.comp_apply, symm_apply_apply] using
      Equiv.prod_comp σ (fun i => E (x' (σ.symm i)) (y i))
  exact congrFun ((congrArg shuffle h).trans
    (shuffle_input (fun z => copies E g (z,y)) σ.symm)) x

theorem sym_copies (E : Matrix H L ℝ) (g : ℕ) :
    sym (copies E g) = rowPower E g := by
  funext ⟨x,y⟩
  rw [sym_comm]
  change av (fun τ : Perm (Fin g) => rowPower E g (x,y ∘ τ)) = _
  simp only [rowPower_col, av_const]

def outerSlot (E : Matrix H L ℝ) (T : Tensor H L g) : Tensor H L (g+1) :=
  fun z => E (z.1 0) (z.2 0) * T (tail z.1, tail z.2)

@[simp] theorem outerSlot_cons (E : Matrix H L ℝ) (T : Tensor H L g)
    (a : H) (b : L) (x : Fin g → H) (y : Fin g → L) :
    outerSlot E T (cons a x,cons b y) = E a b * T (x,y) := by
  simp [outerSlot]

theorem rowPower_head (E : Matrix H L ℝ) (x : Fin (g+1) → H) (y : Fin (g+1) → L) :
    rowPower E (g+1) (x,y) =
       av (fun i => outerSlot E (rowPower E g) (x ∘ Equiv.swap 0 i,y)) := by
  unfold rowPower
  dsimp only
  rw [shuffle_head]
  apply av_congr
  intro i
  simp only [copies, Fin.prod_univ_succ, cons_zero, cons_succ, outerSlot, Function.comp_apply,
    Equiv.swap_apply_left]
  rw [shuffle_smul]
  rfl

variable [Fintype H] [Fintype L]

def mMass (E : Matrix H L ℝ) : ℝ := ∑ a, ∑ b, E a b * E a b

theorem dot_outerSlot (E : Matrix H L ℝ) (F T : Tensor H L g) :
    outerSlot E F ⬝ᵥ outerSlot E T = mMass E * (F ⬝ᵥ T) := by
  rw [dotProduct, sum_words_cons, dotProduct, Fintype.sum_prod_type]
  simp only [outerSlot_cons, mul_sum, mMass]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem mass_outerSlot (E : Matrix H L ℝ) (T : Tensor H L g) :
    mass (outerSlot E T) = mMass E * mass T :=
  dot_outerSlot _ _ _

theorem mass_rowPower (E : Matrix H L ℝ) (g : ℕ) :
    mass (rowPower E (g+1)) =
        outerSlot E (rowPower E g) ⬝ᵥ rowPower E (g+1) := by
  rw [← sym_copies, mass_sym, sym_copies]
  rw [dotProduct, sum_words_cons, dotProduct, sum_words_cons]
  simp only [copies, Fin.prod_univ_succ, cons_zero, cons_succ, outerSlot_cons]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_assoc, ← mul_sum]
  apply congrArg (E a b * ·)
  let T : (Fin g → H) → ℝ := fun x => rowPower E (g+1) (cons a x,cons b y)
  have hT : shuffle T = T := by
    apply shuffle_invariant
    intro x σ
    have h : cons a (x ∘ σ) = (cons a x ∘ Perm.decomposeFin.symm (0,σ)) := by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k <;> simp
    exact (congrArg (fun z => rowPower E (g+1) (z,cons b y)) h).trans
      (rowPower_perm _ _ _ _)
  exact (congrArg ((fun x => copies E g (x,y)) ⬝ᵥ ·) hT).symm.trans
    (shuffle_pair (fun x => copies E g (x,y)) T).symm

end LogRank.Match
