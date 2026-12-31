import SymCostTariff
import Mathlib.Data.Fintype.Prod

namespace SymCost

/-- Two covectors per reverse double slot, one per reverse single. -/
abbrev Cov (a b : ℕ) := (Fin a × Bool) ⊕ Fin b

/-- Equal colours mean equal exterior-power copies. A none wire contracts
    into a single vector instead of a double slot. The two exchange rules
    are the finite combinatorial input from alternating contractions. -/
structure Wires (M N u a b : ℕ) where
  col : Fin u → Fin N
  neg : Fin b → Fin M
  atSlot : Cov a b → Option (Fin u)
  empty : ∀ i j, (∀ c, atSlot c ≠ some i) → (∀ c, atSlot c ≠ some j) →
    col i = col j → i = j
  exchange : ∀ (c d : Cov a b) (i j : Fin u), c ≠ d →
    (∀ e, atSlot e = some i ↔ e = c) → (∀ e, atSlot e = some j ↔ e = d) →
    Sum.map Prod.fst neg c = Sum.map Prod.fst neg d → col i ≠ col j

variable {M N u a b : ℕ}

def Label (w : Wires M N u a b) (i : Fin u) (l : Fin N ⊕ Cov a b) : Prop :=
  match l with
  | .inl v => w.col i = v ∧ ∀ c, w.atSlot c ≠ some i
  | .inr c => w.atSlot c = some i

theorem label_exists (w : Wires M N u a b) (i : Fin u) :
    ∃ l, Label w i l := by
  by_cases h : ∃ c, w.atSlot c = some i
  · obtain ⟨c,hc⟩ := h
    exact ⟨.inr c,hc⟩
  · exact ⟨.inl (w.col i),rfl, fun c he => h ⟨c,he⟩⟩

theorem label_injective (w : Wires M N u a b)
    (lab : Fin u → Fin N ⊕ Cov a b) (hl : ∀ i, Label w i (lab i)) :
    Function.Injective lab := by
  intro i j h
  have hi := hl i
  have hj := hl j
  rw [h] at hi
  cases hv : lab j with
  | inl v =>
    rw [hv] at hi hj
    exact w.empty i j hi.2 hj.2 (hi.1.trans hj.1.symm)
  | inr c =>
    rw [hv] at hi hj
    exact Option.some.inj (hi.symm.trans hj)

theorem wires_bound (w : Wires M N u a b) : u ≤ N+2*a+b := by
  choose lab hl using label_exists w
  have h := Fintype.card_le_of_injective lab (label_injective w lab hl)
  simp only [Cov,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  omega

theorem tight_labels (w : Wires M N u a b) (ht : u = N+2*a+b)
    (lab : Fin u → Fin N ⊕ Cov a b) (hl : ∀ i, Label w i (lab i)) :
    Function.Bijective lab := by
  apply (Fintype.bijective_iff_injective_and_card lab).mpr
  refine ⟨label_injective w lab hl,?_⟩
  simp only [Cov,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem tight_hit (w : Wires M N u a b)
    (lab : Fin u → Fin N ⊕ Cov a b) (hl : ∀ i, Label w i (lab i))
    (hb : Function.Bijective lab) (c : Cov a b) :
    ∃ i, ∀ e, w.atSlot e = some i ↔ e = c := by
  obtain ⟨i,hi⟩ := hb.2 (.inr c)
  refine ⟨i,fun e => ⟨fun he => ?_,fun eq => ?_⟩⟩
  · obtain ⟨j,hj⟩ := hb.2 (.inr e)
    have hj' := hl j
    rw [hj] at hj'
    have hji : j = i := Option.some.inj (hj'.symm.trans he)
    rw [hji,hi] at hj
    exact (Sum.inr.inj hj).symm
  · subst e
    have h := hl i
    rw [hi] at h
    exact h

theorem tight_anti (w : Wires M 1 u a b) (ht : u = 1+2*a+b) :
    Function.Injective (Sum.map Prod.fst w.neg : Cov a b → Fin a ⊕ Fin M) := by
  choose lab hl using label_exists w
  have hb := tight_labels w ht lab hl
  intro c d h
  by_contra ne
  obtain ⟨i,hi⟩ := tight_hit w lab hl hb c
  obtain ⟨j,hj⟩ := tight_hit w lab hl hb d
  exact w.exchange c d i j ne hi hj h (Subsingleton.elim _ _)

theorem tight_single_copy (w : Wires M 1 u a b) (ht : u = 1+2*a+b) :
    a = 0 ∧ b ≤ M := by
  have hf := tight_anti w ht
  have hh := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hh
  have ha : a = 0 := by
    by_contra! h
    have i : Fin a := ⟨0,by omega⟩
    have he := hf (a₁ := .inl (i,true)) (a₂ := .inl (i,false)) rfl
    simp at he
  exact ⟨ha,by omega⟩

end SymCost
