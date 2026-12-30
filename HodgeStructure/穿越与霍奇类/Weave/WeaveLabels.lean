import WeaveTime
import Mathlib.Data.Fintype.EquivFin

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B C : Type*} [Fintype B] {n : B → ℕ} {e : B → Finset C}

abbrev UnitSlots (n : B → ℕ) := Σ x, Fin (n x)
def Represents (e : B → Finset C) (n : B → ℕ) (f : UnitSlots n → C) :=
  ∀ b c, c ∈ e b ↔ ∃ i : Fin (n b), f ⟨b,i⟩ = c

omit [Fintype B] in
theorem represent (he : ∀ b, 1 < (e b).card) (hn : ∀ b, (e b).card ≤ n b) :
    ∃ f, Represents e n f := by
  classical
  have h (b : B) : ∃ g : Fin (n b) → ↥(e b), Function.Surjective g := by
    obtain ⟨x,hx⟩ := card_pos.mp (lt_trans zero_lt_one (he b))
    let : Nonempty ↥(e b) := ⟨⟨x,hx⟩⟩
    let u := (Fintype.equivFinOfCardEq (Fintype.card_coe (e b))).toEmbedding.trans
      (Fin.castLEEmb (hn b))
    exact ⟨_, Function.invFun_surjective u.injective⟩
  choose g hg using h
  refine ⟨fun i => (g i.1 i.2).val,?_⟩
  intro b c
  constructor
  · intro hc
    obtain ⟨i,hi⟩ := hg b ⟨c,hc⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (g b i).property

omit [Fintype B] in
theorem slotSet {f : UnitSlots n → C} (hf : Represents e n f)
    (b : B) (s : Set C) :
    (∀ j, j.fst = b → f j ∈ s) ↔ ↑(e b) ⊆ s := by
  constructor
  · intro h c hc
    obtain ⟨i,rfl⟩ := (hf b c).mp hc
    exact h ⟨b,i⟩ rfl
  · rintro h ⟨a,i⟩ rfl
    exact h ((hf a _).mpr ⟨i,rfl⟩)

theorem slotCount [DecidableEq B] (n : B → ℕ) (b : B) :
    copies (fun i : UnitSlots n => i.1) b = n b := by
  unfold copies
  rw [Fintype.sum_sigma]
  apply Eq.trans _ (Fintype.sum_ite_eq' b (fun x => (n x : ℤ)))
  apply sum_congr rfl
  intro i _
  by_cases h : i = b <;> simp [h]

end
end FiniteHodge
