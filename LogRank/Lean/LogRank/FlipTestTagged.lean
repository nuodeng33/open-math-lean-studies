module

public import LogRank.FlipTestBasic

/-! Lift every short completion to a larger alphabet, charging its truth table once and its tags once per position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}
variable [Fintype Z] [Nonempty Z] {f : X → Y → Bool} {l : Z → X} {e : Z → Y}
    {W : Words Z m} {c : Bool} {H : Grid d}

theorem tag_count (q : Range a r n d m) :
    3*a+5+a*m + (2^d*2^d) + (d+d)*m ≤ 3*scale a+5+scale a*m := by
  have hd := q.tags.trans q.hi
  have he : 2^d*2^d ≤ 2*m := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide)
      (show d+d ≤ n by have := q.tags;omega)).trans (by have := q.large;omega)
  have hu := Nat.mul_le_mul_right m (show d+d ≤ a by omega)
  unfold scale
  rw [add_mul (2*a),mul_assoc 2 a]
  omega

theorem tagged (q : Range a r n d m)
    (hW : Fintype.card Z^m ≤ 2^(3*a+5+a*m)*W.card)
    (h : ∀ w ∈ W, easy f l e n d w) :
    ∃ H : Grid d, ∃ V : Words (Tagged Z d) m,
      Fintype.card (Tagged Z d)^m ≤ 2^(3*scale a+5+scale a*m)*V.card ∧
        ∀ v ∈ V, Computes (sample (lift f H) (rowTag l) (colTag e) v) n := by
  let R (H : Grid d) (w : Fin m → Z) :=
    ∃ (u v : Fin m → Fin (2^d)), Computes (mask (sample f l e w) H u v) n
  obtain ⟨H,U,_,hu,hg⟩ := Sample.fix_code W (Nested.start_trace hW).alive R h
  choose! u v hv using hg
  let x (w : Fin m → Z) (j : Fin m) : Tagged Z d := (w j,u w j,v w j)
  have hi : Function.Injective x :=
    fun _ _ hh => funext fun j => congrArg Prod.fst (congrFun hh j)
  refine ⟨H,U.image x,?_,?_⟩
  · have ht := hW.trans (Nat.mul_le_mul_left _ hu)
    have hc : Fintype.card (Grid d) = 2^(2^d*2^d) := by
      simp only [Grid,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_mul]
    rw [hc,← mul_assoc,← pow_add] at ht
    rw [card_image_of_injective _ hi]
    simp only [Tagged,Fintype.card_prod,Fintype.card_fin]
    rw [mul_pow,← pow_add,← pow_mul]
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [mul_right_comm,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (tag_count q))
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact hv _ hw

end LogRank.FlipTest
