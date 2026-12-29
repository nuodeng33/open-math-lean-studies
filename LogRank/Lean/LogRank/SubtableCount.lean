module

public import LogRank.SubtablePool

/-! Count the extension rules and the sample positions each rule may inspect. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {l : Fin m → X} {e : Fin m → Y}
    {S T : Finset (Fin m)} {a : Bool}

variable [Fintype X] {p : Reader X m}

theorem depends (hp : p ∈ pool f m d c) : Reads p (d*2^c) := by
  induction c generalizing p with
  | zero =>
    rw [pool] at hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp hp
    simpa using leaf_reads f w
  | succ k ih =>
    rw [pool] at hp
    obtain ⟨⟨a,q,r⟩,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hr⟩ := mem_product.mp (mem_product.mp hw).2
    obtain ⟨A,ha,hA⟩ := ih hq
    obtain ⟨B,hb,hB⟩ := ih hr
    refine ⟨A ∪ B,(card_union_le A B).trans ?_,fun s t ht => ?_⟩
    · rw [pow_succ,← mul_assoc]
      omega
    dsimp only at hA hB
    simp only [pair,joinR,hA s t (fun i hi => ht i (mem_union_left _ hi)),
      hB s t (fun i hi => ht i (mem_union_right _ hi))]

def bits (m d c : ℕ) := (2+height m*d)*2^c

theorem count_pool (f : X → Y → Bool) (m d c : ℕ) :
    2*(pool f m d c).card ≤ 2^bits m d c := by
  induction c with
  | zero =>
    rw [pool]
    apply (Nat.mul_le_mul_left _ card_image_le).trans
    simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Index,Fintype.card_fun,
      Fintype.card_option,Fintype.card_fin,bits,pow_zero,mul_one,pow_add,pow_mul]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_two_height m)) d)
  | succ k ih =>
    let D := pool f m d k
    have he : 2*(D.card) ≤ 2^bits m d k := ih
    rw [pool]
    apply (Nat.mul_le_mul_left _ card_image_le).trans
    simp only [card_product,card_univ,Fintype.card_bool]
    rw [show bits m d (k+1) = bits m d k*2 by unfold bits;rw [pow_succ,mul_assoc],
      pow_mul]
    exact (le_of_eq (by change 2*(2*(D.card*D.card)) = (2*D.card)^2; ring)).trans
      (Nat.pow_le_pow_left he 2)

end LogRank.Subtable
