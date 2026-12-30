module

public import LogRank.FlipsList

/-! An inverse-s fraction of any finite domain is hit by at least
three quarters of all ordered blocks of length twice s. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flips

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z I : Type} {a b d h k m n r s t : ℕ}


variable [Fintype Y]

def meet (s : ℕ) (A : Finset Y) := univ.filter fun z : Row Y (2*s) => ∃ j, z j ∈ A

theorem dense (hs : 0 < s) (A : Finset Y) (hh : Fintype.card Y ≤ s*A.card) :
    3*Fintype.card (Row Y (2*s)) ≤ 4*(meet s A).card := by
  let T := (meet s A)ᶜ
  have hn (z : T) (j : Fin (2*s)) : z.val j ∉ A :=
    fun h => mem_compl.mp z.property (mem_filter.mpr ⟨mem_univ _,j,h⟩)
  let p (z : T) (j : Fin (2*s)) : ↥(Aᶜ) := ⟨z.val j,mem_compl.mpr (hn z j)⟩
  have hi : Function.Injective p := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have hT : T.card ≤ (Fintype.card Y - A.card)^(2*s) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl] using
      Fintype.card_le_of_injective p hi
  have h₀ : (Fintype.card Y - A.card)*s ≤ (s-1)*Fintype.card Y := by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,mul_comm (Fintype.card Y),mul_comm A.card]
    omega
  have h₁ : 2*(Fintype.card Y-A.card)^s ≤ Fintype.card Y^s := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hs s)
    rw [mul_assoc,← mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₀ _)).trans
      (by rw [mul_pow,← mul_assoc,mul_comm (_^s) (s^s)]
          exact Nat.mul_le_mul_right _ (Abundant.decay hs))
  have hu : 4*T.card ≤ Fintype.card (Row Y (2*s)) := by
    apply (Nat.mul_le_mul_left _ hT).trans
    unfold Row
    rw [Fintype.card_fun,Fintype.card_fin,mul_comm 2 s,pow_mul,pow_mul,
      show 4 = 2^2 by decide,← mul_pow]
    exact Nat.pow_le_pow_left h₁ _
  have he : T.card + (meet s A).card = Fintype.card (Row Y (2*s)) := card_compl_add_card _
  omega

end LogRank.Flips
