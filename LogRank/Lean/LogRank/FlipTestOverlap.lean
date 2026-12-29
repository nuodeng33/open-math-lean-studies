module

public import LogRank.FlipTestUniform

/-! The two sides may be restricted independently. Their common list positions suffice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

/-- An overlap of three quarters of the target length suffices.
The unpaired rows and columns may be arbitrary. -/
theorem Uniform.independent {F : Fin (2^a) → Fin (2^a) → Bool}
    (h : Uniform F r) (q : Range a r n d m)
    (S T : Finset (Fin (2^a))) (hs : S.card ≤ 2^n) (ht : m ≤ (S ∩ T).card) :
    Resistant (Subtable.cut F S T) n d := by
  let U := S ∩ T
  let i := (Fin.castLEEmb ht).trans U.equivFin.symm.toEmbedding
  let l : Fin m ↪ Fin (2^a) := i.trans (Function.Embedding.subtype _)
  let x : Fin m → ↥S := fun j => ⟨l j,(mem_inter.mp (i j).property).1⟩
  let y : Fin m → ↥T := fun j => ⟨l j,(mem_inter.mp (i j).property).2⟩
  exact (h q l).pull (by rwa [Fintype.card_coe]) x y (fun _ _ => rfl)

def Durable (F : Fin (2^a) → Fin (2^a) → Bool) (d : ℕ) :=
  ∀ (S T : Finset (Fin (2^a))), 7*2^a ≤ 8*S.card → 7*2^a ≤ 8*T.card →
    Resistant (Subtable.cut F S T) a d

theorem Uniform.deletions {F : Fin (2^a) → Fin (2^a) → Bool}
    (h : Uniform F r) (ha : 4 ≤ a) (hd : 2*d ≤ a)
    (ht : 2^(d+6)*(r+1) ≤ 2^a) : Durable F d := by
  intro S T hs hu
  have cap (U : Finset (Fin (2^a))) : U.card ≤ 2^a :=
    (card_le_univ U).trans (Fintype.card_fin _).le
  have hx := card_union_add_card_inter S T
  have hy := cap (S ∪ T)
  exact h.independent (m := (S ∩ T).card)
    ⟨ha,le_rfl,hd,ht,cap _,by omega⟩ S T (cap _) le_rfl

theorem Uniform.full {F : Fin (2^a) → Fin (2^a) → Bool}
    (h : Uniform F r) (ha : 4 ≤ a) (hd : 2*d ≤ a)
    (ht : 2^(d+6)*(r+1) ≤ 2^a) : Resistant F a d :=
  h (n := a) (m := 2^a) ⟨ha,le_rfl,hd,ht,le_rfl,by omega⟩ (Function.Embedding.refl _)

end LogRank.FlipTest
