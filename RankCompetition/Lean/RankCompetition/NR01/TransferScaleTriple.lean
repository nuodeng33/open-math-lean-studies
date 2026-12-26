module

public import RankCompetition.NR01.TransferScaleMinimal

/-! At every primitive power a sparsest factorization has
either all terms determined over the cyclotomic field or at
least three exceptional terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n k r : ℕ} {X : Fin r → Term n} {a b : Fin r}

def table (X : Fin r → Term n) : Table n r := fun i l j => (X l).val i j

lemma Gives.entries (h : Gives X) : Entries (table X) := by
  refine ⟨h,fun i l j x y => ?_⟩
  unfold table Term.val
  ring

def Regular (k : ℕ) (a : Term n) := Core n k a.u a.v

lemma live_of_not_regular {a : Term n} (ha : ¬Regular k a) : a.Live := by
  by_contra hh
  apply ha
  intro i j
  have hz : a.u i*a.v j = 0 := by
    by_contra! he
    exact hh ⟨⟨i,(mul_ne_zero_iff.mp he).1⟩,⟨j,(mul_ne_zero_iff.mp he).2⟩⟩
  rw [hz]
  exact ⟨0,0,1,by simp,by simp,by simp⟩

lemma Gives.complete (h : Gives X) (hn : 0 < n)
    (hd : ∀ l, l ≠ a → Regular k (X l)) : Regular k (X a) := by
  intro i j
  change Defined n k (table X i a j)
  rw [h.entries.remaining]
  exact Defined.sub ⟨_,entry hn k i j⟩ (Defined.total fun l hl => hd l (mem_erase.mp hl).1 i j)

lemma Sparse.complete (h : Sparse X) (hn : 0 < n) (hk : Nat.Coprime k n) (hne : a ≠ b)
    (hd : ∀ l, l ≠ a → l ≠ b → Regular k (X l)) : Regular k (X a) := by
  by_contra ha
  have hb : ¬Regular k (X b) := by
    intro hb
    apply ha
    apply h.1.complete hn
    intro l hl
    by_cases he : l = b
    · exact he.symm ▸ hb
    exact hd l hl he
  have h₂ : Two n k (X a).u (X a).v (X b).u (X b).v :=
    ⟨hn,hk,h.1.entries.two hn hne hd⟩
  have ea := h.efficient hne
  have la := live_of_not_regular ha
  have lb := live_of_not_regular hb
  exact ha (h₂.both (ea.separate la) (ea.swap.separate lb)
    (ea.different la lb) (ea.flip.different la.flip lb.flip)).1

theorem Sparse.triple (h : Sparse X) (hn : 0 < n) (hk : Nat.Coprime k n)
    (ha : ¬Regular k (X a)) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬Regular k (X b) ∧ ¬Regular k (X c) := by
  obtain ⟨b,hb,hb'⟩ : ∃ b, b ≠ a ∧ ¬Regular k (X b) := by
    by_contra! hh
    exact ha (h.1.complete hn hh)
  by_contra! hh
  apply ha
  apply h.complete hn hk hb.symm
  intro c hc hc'
  exact hh b c hb.symm hc.symm hc'.symm hb'

theorem Sparse.closure (h : Sparse X) (hn : 0 < n) (hk : Nat.Coprime k n) (hne : a ≠ b)
    (hc : ∀ l, l ≠ a → l ≠ b → ∀ i j, Known (pattern (table X)) i l j) :
    ∀ l, Regular k (X l) := by
  have hd (l) (ha : l ≠ a) (hb : l ≠ b) : Regular k (X l) :=
    fun i j => (hc l ha hb i j).field h.1.entries hn hk
  intro l
  by_cases ha : l = a
  · subst l
    exact h.complete hn hk hne hd
  by_cases hb : l = b
  · subst l
    exact h.complete hn hk hne.symm (fun m hm hm' => hd m hm' hm)
  exact hd l ha hb

end RankCompetition.NR01.Transfer.Scale
