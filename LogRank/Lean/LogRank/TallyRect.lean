module

public import LogRank.TallyMass
public import LogRank.Menu

/-! Take one legal monochromatic rectangle inside the common protocol patch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable {f : X → Y → Bool} {a : Bool} {R : Finset X} {C : Finset Y}
    {S : Finset Z}

theorem leaf (hp : Relay.Patch f R C d) (l : Z → X) (e : Z → Y)
    (hs : S.Nonempty)
    (ha : ∀ z ∈ S, l z ∈ R ∧ e z ∈ C ∧ f (l z) (e z) = a) :
    ∃ T ⊆ S, S.card ≤ 2^d * T.card ∧
      ∃ G : LegalRect f a, ∀ z ∈ T, l z ∈ G.val.1 ∧ e z ∈ G.val.2 := by
  obtain ⟨P,hd,he⟩ := hp
  have hP : Computes P.eval d := ⟨P,rfl,hd⟩
  obtain ⟨A,B,h⟩ := hP.covers a
  obtain ⟨i,T,ht,hc,hg⟩ := Sample.fix_code S hs
    (fun i z => l z ∈ A i ∧ e z ∈ B i) (by
      intro z j
      obtain ⟨hl,hr,hv⟩ := ha z j
      exact (h _ _).mp ((he _ hl _ hr).trans hv))
  rw [Fintype.card_fin] at hc
  refine ⟨T,ht,hc,⟨(↑R ∩ A i,↑C ∩ B i),?_⟩,fun z j => ?_⟩
  · intro x hx y hy
    exact (he _ hx.1 _ hy.1).symm.trans ((h x y).mpr ⟨i,hx.2,hy.2⟩)
  obtain ⟨hl,hr,_⟩ := ha z (ht j)
  exact ⟨⟨hl,(hg z j).1⟩,⟨hr,(hg z j).2⟩⟩

variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]

/-- The rectangle meets paired occurrences. Its size is measured on the
given list with multiplicities, not under a product law. -/
theorem rectangle {U : Finset X} {V : Finset Y} (h : Request f U V t m b)
    (l : Z → X) (e : Z → Y) (ha : ∀ z, f (l z) (e z) = a) :
    ∃ T : Finset Z, Fintype.card Z ≤ 2^(b+(t+2))*T.card ∧
      ∃ G : LegalRect f a, ∀ z ∈ T, l z ∈ G.val.1 ∧ e z ∈ G.val.2 := by
  obtain ⟨R,C,hp,hs⟩ := paired h l e
  have hz := card_pos.mp (Nat.pos_of_mul_pos_left
    ((Fintype.card_pos (α := Z)).trans_le hs))
  obtain ⟨T,_,ht,he⟩ := leaf hp l e hz (a := a) (fun z j =>
    ⟨(mem_filter.mp j).2.1,(mem_filter.mp j).2.2,ha z⟩)
  refine ⟨T,?_,he⟩
  rw [pow_add,mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left _ ht)

end LogRank.Tally
