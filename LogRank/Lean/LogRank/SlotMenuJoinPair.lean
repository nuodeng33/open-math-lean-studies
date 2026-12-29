module

public import LogRank.SlotMenuJoinRank

/-! Either of two policies can use a joint mask. The same additional
pair of unit labels is attached to both sides of the factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Matrix BlockTilt
open scoped Classical
variable {X Y : Type} {k h n : ℕ}

private theorem carry (a : Policy X Y k) (b : Policy X Y h) (c : Policy X Y n)
    (hp : ∀ x i, c.P x ⬝ᵥ c.P i = (a.P x ⬝ᵥ a.P i) * (b.P x ⬝ᵥ b.P i))
    (hq : ∀ j y, c.Q j ⬝ᵥ c.Q y = (a.Q j ⬝ᵥ a.Q y) * (b.Q j ⬝ᵥ b.Q y))
    (t : ℝ) : attainable t a ⊆ attainable t c := by
  rintro F ⟨Z,_,L,R,hL,hR,he⟩
  refine ⟨Z × b.I × b.J,inferInstance,
    fun i => Matrix.of fun j => tensor (L i j) (tensor (b.P i) (b.Q j)),
    fun y => Matrix.of fun x => tensor (R y x) (tensor (b.P x) (b.Q y)),?_,?_,?_⟩
  · intro i j
    change tensor (L i j) _ ⬝ᵥ tensor (L i j) _ ≤ t
    rw [mul_dot,mul_dot,b.unitP,b.unitQ,one_mul,mul_one]
    exact hL i j
  · intro y x
    change tensor (R y x) _ ⬝ᵥ tensor (R y x) _ ≤ t
    rw [mul_dot,mul_dot,b.unitP,b.unitQ,one_mul,mul_one]
    exact hR y x
  intro i y j x
  change tensor (L i j) _ ⬝ᵥ tensor (R y x) _ = _
  rw [mul_dot,mul_dot,he,hp,hq,dotProduct_comm (b.P i) (b.P x)]
  ring

variable [Fintype X] [Fintype Y]

def Policy.combine (a : Policy X Y k) (b : Policy X Y h) : Policy X Y (k+h) where
  I := a.I × b.I
  J := a.J × b.J
  P := jointRows a.P b.P
  Q := jointRows a.Q b.Q
  unitP x := by rw [jointRows_dot,a.unitP,b.unitP,one_mul]
  unitQ y := by rw [jointRows_dot,a.unitQ,b.unitQ,one_mul]
  boundP := (jointRows_rank _ _).trans ((Nat.mul_le_mul a.boundP b.boundP).trans_eq
    (pow_add _ _ _).symm)
  boundQ := (jointRows_rank _ _).trans ((Nat.mul_le_mul a.boundQ b.boundQ).trans_eq
    (pow_add _ _ _).symm)

theorem Policy.combine_left (a : Policy X Y k) (b : Policy X Y h) (t : ℝ) :
    attainable t a ⊆ attainable t (a.combine b) :=
  carry a b _ (jointRows_dot a.P b.P) (jointRows_dot a.Q b.Q) t

theorem Policy.combine_right (a : Policy X Y k) (b : Policy X Y h) (t : ℝ) :
    attainable t b ⊆ attainable t (a.combine b) :=
  carry b a _ (fun x i => (jointRows_dot a.P b.P x i).trans (mul_comm _ _))
    (fun j y => (jointRows_dot a.Q b.Q j y).trans (mul_comm _ _)) t

end LogRank.SlotMenu
