module

public import LogRank.TurnsHardRank
public import LogRank.Strips

/-! The initial table requires the receiver's bit. A single inactive row
and a zero column make the rank calculation exact at every subsequent depth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Matrix LogRankConjecture
open scoped Classical

variable {X Y : Type} {k N d : ℕ} {f : X → Y → Bool}

/-- A single table excludes every eligible ordered list on every retained
rectangle. The strict column inequality is needed only at depth zero. -/
def Resistant [Fintype X] [Fintype Y] (f : X → Y → Bool) (k N : ℕ) : Prop :=
  ∀ l : List ℕ, l.length = k → (∀ w ∈ l, 4*(w+2) < N) →
    ∀ (S : Finset X) (T : Finset Y),
      Fintype.card X ≤ 4*S.card → Fintype.card Y < 2*T.card →
        ¬ Play l (fun (x : ↥S) (y : ↥T) => f x.val y.val)

def firstTable (i : Fin 5) (b : Bool) := decide (i ≠ 0) && b

theorem first_minor : PaddedIdentity firstTable 1 :=
  ⟨⟨0,by simp [firstTable]⟩,⟨false,by simp [firstTable]⟩,
    Unit,inferInstance,fun _ => 1,fun _ => true,Fintype.card_unit,by simp [firstTable]⟩

theorem first_rank : (commMatrix firstTable).rank = 1 := by
  let u (i : Fin 5) := if i = 0 then (0:ℝ) else 1
  let v (b : Bool) := if b then (1:ℝ) else 0
  have he : commMatrix firstTable = vecMulVec u v := by
    ext i b
    by_cases h : i = 0 <;> cases b <;> simp [firstTable,commMatrix,vecMulVec_apply,u,v,h]
  exact le_antisymm (he.symm ▸ rank_vecMulVec_le u v) first_minor.rank

theorem first_short : Computes firstTable 2 :=
  (computes_direct (h := 1) (by simp) (Function.swap firstTable)).swap

theorem first_resists (N : ℕ) : Resistant firstTable 0 N := by
  intro l hl _ S T hs ht hp
  obtain rfl := List.eq_nil_of_length_eq_zero hl
  rw [Fintype.card_fin] at hs
  rw [Fintype.card_bool] at ht
  have hx : ∃ i ∈ S, i ≠ 0 := by
    by_contra! h
    have hh : S ⊆ {0} := fun i hi => mem_singleton.mpr (h i hi)
    have hv := card_le_card hh
    rw [card_singleton] at hv
    omega
  obtain ⟨i,hi,hn⟩ := hx
  have hT : T = univ := eq_univ_of_card T
    (le_antisymm (card_le_univ _) (by rw [Fintype.card_bool]; omega))
  subst T
  cases hp with
  | done out he =>
    have h := (he ⟨i,hi⟩ ⟨true,mem_univ _⟩).symm.trans (he ⟨i,hi⟩ ⟨false,mem_univ _⟩)
    simp [firstTable,hn] at h

theorem indexed_computes (hn : 0 < N) (h : Computes f d) :
    Computes (indexed N f) (height N + d) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have hi : Fintype.card (Fin N) ≤ 2^height N :=
    (Fintype.card_fin _).trans_le (lt_two_height _).le
  have hp (i : Fin N) : Computes (fun (u : Fin N → Y) (z : Fin N × X) => f z.2 (u i)) d :=
    h.swap.pullInputs (fun u : Fin N → Y => u i) (fun z : Fin N × X => z.2)
  unfold Computes at hp
  choose P he hd using hp
  obtain ⟨Q,hQ,hq⟩ := sendRight hi Prod.fst P hd
  refine ⟨Q,?_,hQ⟩
  funext u z
  rw [hq,he]
  rfl

theorem Resistant.step [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : Resistant f k N) : Resistant (indexed N f) (k+1) N := by
  intro l hl hw S T hs ht hp
  cases l with
  | nil => simp at hl
  | cons w l =>
    obtain ⟨A,B,ha,hb,hp'⟩ := eliminate (hw w List.mem_cons_self) hs ht.le hp
    exact h l (by simpa using hl) (fun i hi => hw i (List.mem_cons_of_mem _ hi)) A B ha hb hp'

end LogRank.Turns
