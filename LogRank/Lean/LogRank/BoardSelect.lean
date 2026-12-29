module

public import LogRank.BoardRecover

/-! One public direction recovers a majority of each prescribed column subfamily. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}

variable {S : Finset I} {T : I → B → B}

def endpoint (T : I → B → B) (e : Col s Y → B) (y : Y) (i : I) (w : Word s) :=
  T i (e (w,y))

theorem good_for_each [Fintype B] (x₀ : X) (g : Row s X → B → Bool)
    (y : Y) (hd : Dominated S (endpoint T e y)) :
    S.card ≤ 2*(S.filter fun i => usable x₀ g e (T i) y).card := by
  apply (half hd (miss x₀ g) (misses x₀ g)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  unfold Fail miss at hn
  push Not at hn
  exact mem_filter.mpr ⟨hi,hn⟩

theorem many (hs : S.Nonempty) (P : I → Z → Prop)
    (hp : ∀ z, S.card ≤ 2*(S.filter fun i => P i z).card) (A : Finset Z) :
    ∃ i ∈ S, A.card ≤ 2*(A.filter (P i)).card := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun i => (A.filter (P i)).card) hs
  refine ⟨i,hi,?_⟩
  have hu := sum_le_sum (s := A) (fun z _ => hp z)
  have hv : ∑ z ∈ A, (S.filter fun i => P i z).card = ∑ i ∈ S, (A.filter (P i)).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [sum_const,smul_eq_mul,← mul_sum,hv] at hu
  have hh := sum_le_card_nsmul S _ _ hm
  rw [smul_eq_mul] at hh
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hs)
  apply (hu.trans (Nat.mul_le_mul_left _ hh)).trans_eq
  ring

theorem select [Fintype B] (x₀ : X) (g : Row s X → B → Bool)
    (hs : S.Nonempty) (hd : ∀ y, Dominated S (endpoint T e y)) (p : Z → Y) :
    Extracts (fun U => ∃ i ∈ S, ∀ z ∈ U, usable x₀ g e (T i) (p z)) 2 := by
  intro A
  obtain ⟨i,hi,h⟩ := many hs (fun i z => usable x₀ g e (T i) (p z))
    (fun z => good_for_each x₀ g _ (hd (p z))) A
  exact ⟨_,filter_subset _ _,h,i,hi,fun _ hz => (mem_filter.mp hz).2⟩

end LogRank.Switchboard
