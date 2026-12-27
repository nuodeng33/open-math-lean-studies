module

public import StructureCompetition.Transition45.Cardinal

/-! Seven labeled neighborhoods and four independent signed walls in the simultaneous transition problem. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P I : Type*} {J : I → Type*}

def swapSubtype (Q : (i : I) → J i → Prop) :
    {z : Sigma J // Q z.1 z.2} ≃ (Σ i, {a : J i // Q i a}) where
  toFun z := ⟨z.1.1,z.1.2,z.2⟩
  invFun z := ⟨⟨z.1,z.2.1⟩,z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem visible_sum [Fintype I] [∀ i, Finite (J i)]
    (vis : ∀ i, P → J i → Prop) (q : P) :
    visibleCount (visible vis) q = ∑ i, visibleCount (vis i) q :=
  (Nat.card_congr (swapSubtype fun i => vis i q)).trans Nat.card_sigma

theorem visible_const [Fintype I] (c : P → Prop) [DecidablePred c] (q : P) :
    visibleCount (fun p (_ : I) => c p) q = if c q then Fintype.card I else 0 := by
  classical
  rw [visibleCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  by_cases h : c q <;> simp [h]

abbrev Site := (Fin 3 ⊕ Unit) ⊕ Fin 3
abbrev Signs := Fin 4 → Bool

def Tag : Site → Type
  | .inl _ => Unit
  | .inr _ => Bool

instance (i : Site) : Fintype (Tag i) := by
  cases i <;> unfold Tag <;> infer_instance

def shows (W : P → Shape) : Site → P → Prop
  | .inl (.inl _),_ => True
  | .inl (.inr _),q => 0 < W q 0
  | .inr i,q => 0 < W q i.succ

def active (W : P → Shape) (i : Site) (q : P) (_ : Tag i) := shows W i q

def clear (W : P → Shape) : Site → P → Prop
  | .inl _,_ => True
  | .inr i,q => W q i.succ ≠ 0

def bits (σ : Signs) :=
  3 + (if σ 0 then 1 else 0) + 2 * (∑ i : Fin 3, if σ i.succ then 1 else 0 : ℕ)

def chamber (σ : Signs) (x : Shape) : Prop :=
  ∀ i, if σ i then 0 < x i else x i < 0

theorem site_count : Nat.card Site = 7 := by simp [Site]
theorem sign_count : Nat.card Signs = 16 := by simp [Signs,Nat.card_eq_fintype_card]

end
end StructureCompetition.Transition45
