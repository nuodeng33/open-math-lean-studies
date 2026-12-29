module

public import LogRank.BoardBarrier

/-! An explicit exceptional set, uniform over the entire subtable and independent of the derivative protocols. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}
variable {S : Finset I} {T : I → B → B}
variable [Fintype X] [Fintype Y] [Fintype B]

variable [Fintype I]

def badSet (x₀ : X) (g : Row s X → B → Bool) (T : I → B → B) (e : Col s Y → B) :=
  univ.filter (fun i => ¬ ∀ y, usable x₀ g e (T i) y)

omit [Fintype X] [Fintype Y] in
theorem one_target (x₀ : X) (g : Row s X → B → Bool) (ht : Common T) (e : Col s Y → B) (y : Y) :
    2^s * (univ.filter (fun i => ¬ usable x₀ g e (T i) y)).card ≤ Fintype.card I := by
  let q := e (fun _ => 0,y)
  let M := fun z => (univ.filter fun i => T i q = z).card
  have hu : ∑ z, M z = Fintype.card I := by
    unfold M
    rw [← card_eq_sum_card_fiberwise (f := fun i => T i q) (fun _ _ => mem_univ _),card_univ]
  have hv (w z) : (univ.filter fun i => endpoint T e y i w = z).card ≤ M z :=
    (ht (e (w,y)) q z).le
  apply le_trans _ ((incidence hv (miss x₀ g) (misses x₀ g)).trans_eq hu)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun w j => ?_⟩
  exact of_not_not fun hn => (mem_filter.mp hi).2 ⟨w,j,hn⟩

omit [Fintype X] in
theorem exceptional (x₀ : X) (g : Row s X → B → Bool) (ht : Common T) (e : Col s Y → B) :
    2^s * (badSet x₀ g T e).card ≤ Fintype.card Y * Fintype.card I := by
  let U y := univ.filter (fun i => ¬ usable x₀ g e (T i) y)
  have hs : badSet x₀ g T e ⊆ univ.biUnion U := by
    intro i hi
    obtain ⟨y,hy⟩ := not_forall.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)).trans
  rw [mul_sum]
  exact (sum_le_sum (fun y _ => one_target x₀ g ht e y)).trans_eq
    (by rw [sum_const,smul_eq_mul,card_univ])

end LogRank.Switchboard
