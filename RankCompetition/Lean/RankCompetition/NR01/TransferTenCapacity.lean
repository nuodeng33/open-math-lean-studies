module

public import RankCompetition.NR01.TransferTenPairStep

/-! The two possible final sizes impose simultaneous bounds on
the number of steps and on the number of labels introduced.
These bounds hold at every earlier step as well. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

def Capacity (A : NineSets) :=
  let l := (lower A 1).card
  l ≤ 9 ∧ A.card ≤ 10 ∧ A.card ≤ l+2 ∧ (l = 9 → A.card ≤ 9)

variable {p i k : ℕ} {S : Finset Ix} {x : Layer} {a : Ix}
  {A : NineSets} {X D : Atom} {v : Atom → ℕ}

lemma canon_narrow (ha : Canonical v A) (hs : Simple A) : Narrow A := by
  induction ha with
  | empty => exact .empty
  | @add B Y T _ hn hb hd _ ih =>
    exact .add (ih (hs.sub (subset_insert _ _))) (hs.1 _ (mem_insert_self _ _)) hn hb hd

lemma count_step (hb : Birth A X D) (hx : X.card = 5) (ha : A.Nonempty)
    (hd : D.card ≤ 2) :
    (D.card = 1 ∧ (lower (insert X A) 1).card = (lower A 1).card + 1) ∨
    (D.card = 2 ∧ (lower (insert X A) 1).card = (lower A 1).card) := by
  rw [hb.cost hx (by decide)]
  rcases (show D.card = 1 ∨ D.card = 2 by have := hb.started ha;omega) with he|he
  · left
    exact ⟨he,by rw [he];rfl⟩
  right
  exact ⟨he,by rw [he];rfl⟩

lemma previous (hc : Capacity (insert X A)) (hn : X ∉ A)
    (hb : Birth A X D) (hx : X.card = 5) (ha : A.Nonempty) (hd : D.card ≤ 2) :
    Capacity A := by
  have he := count_step hb hx ha hd
  simp only [Capacity,card_insert_of_notMem hn] at hc ⊢
  omega

lemma At.extend (g : At p x i S) (hv : Key p v) (hn : maskCell p a ∉ family p S)
    (ha : (family p S).Nonempty) (hs : Sound (family p S))
    (ht : Sound (insert (maskCell p a) (family p S)))
    (hl : Last v (insert (maskCell p a) (family p S)) (maskCell p a))
    (hb : Birth (family p S) (maskCell p a) D) (hd : D.card ≤ 2)
    (hc : Capacity (insert (maskCell p a) (family p S))) :
    onBit (ready (fields p) x (family p S).card a.val) i := by
  unfold ready
  dsimp only
  rw [on_and,on_or,on_and,on_and,on_neg g.bound]
  refine ⟨?_,g.no_later hv hn hs ht hl⟩
  have he := count_step hb (g.board.complete a) ha hd
  have hprev := previous hc hn hb (g.board.complete a) ha hd
  simp only [Capacity,card_insert_of_notMem hn] at hc hprev
  let c := (lower (family p S) 1).card
  have hc' : c ≤ 9 := hprev.1
  have hmem : c ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hobs : onBit (how (fields p) x c) i := (g.labels_test (by omega : c < 16)).mpr rfl
  rcases he with ⟨he,hh⟩|⟨he,hh⟩
  · refine Or.inl ⟨g.one_ready hb he,on_some.mpr ⟨c,hmem,?_⟩⟩
    rw [ite_eq_left]
    · exact hobs
    simp only [beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    unfold c
    simp only [true_and]
    omega
  refine Or.inr ⟨g.two_ready hv hn hs ht hl hb he,on_some.mpr ⟨c,hmem,?_⟩⟩
  rw [ite_eq_left]
  · exact hobs
  simp only [beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold c
  simp only [true_and]
  omega
end RankCompetition.NR01.Odd.Ten.Fast
