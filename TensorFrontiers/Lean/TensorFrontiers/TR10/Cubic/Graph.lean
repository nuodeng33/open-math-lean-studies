module

public import TensorFrontiers.TR10.Cubic.Graph.Clique
public import TensorFrontiers.TR10.Cubic.Graph.Zone
public import TensorFrontiers.TR10.Cubic.Normalize.Kernel

/-! Public graph certificate for the cubic construction. -/

@[expose] public section
set_option autoImplicit false
open Finset
open TensorFrontiers.TR10.Cubic.Normalize

namespace TensorFrontiers.TR10.Cubic.Graph

variable {n m : ℕ}

structure PatchFacts (p : Fin m → Fin n → ℂ) (i : Fin n)
    (S : Finset (Fin m)) (N : Finset (Fin n)) : Prop where
  size : S.card + 6 ≤ 2 * N.card
  count : entryCount p S N + 8 ≤ 2 * S.card + 5 * N.card
  external : External p N
  gap : ∀ j ∈ N, ∀ k ∈ N, shares p j k → ¬ pairedOn p S j k →
    i.val < 12 ∧ j.val / 3 = i.val / 3 ∧ k.val / 3 = i.val / 3 ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k
  zone : i.val < 12 → ∀ j ∈ N, j.val < 132
  core : i.val < 12 → ∀ j ∈ N, j.val < 12 → j.val / 3 = i.val / 3

variable {p : Fin m → Fin n → ℂ} {S : Finset (Fin m)}
  {N B : Finset (Fin n)} {i : Fin n}
  {V : Submodule ℂ (Fin n → ℂ)} {c A : Fin m → ℂ}

theorem PatchFacts.budget (h : PatchFacts p i S N) (hr : Region p S N)
    (ht : Tetra p V) : Budget p S N :=
  budget_of_count hr ht h.count

theorem PatchFacts.ordinary (h : PatchFacts p i S N) (hi : 12 ≤ i.val) :
    Defect p c A S N := by
  left
  intro j hj k hk he
  by_contra hx
  exact (not_lt.mpr hi) (h.gap j hj k hk he hx).1

theorem PatchFacts.special (h : PatchFacts p i S N) {a b : Fin n}
    (ha : a.val / 3 = i.val / 3) (hb : b.val / 3 = i.val / 3)
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (hv : VanishesOff p c A N) (hz : squareMap p c A a b ≠ 0) :
    Defect p c A S N := by
  refine Or.inr ⟨a,b,hv,hz,?_⟩
  intro j hj k hk he hn
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := h.gap j hj k hk he hn
  omega

theorem PatchFacts.omitted (h : PatchFacts p i S N) (hi : i.val < 12)
    (hb : ∀ j ∈ N, 12 ≤ j.val → j ∈ B) : (N \ B).card ≤ 3 := by
  have ht (j : Fin n) (hj : j ∈ N \ B) : j.val / 3 = i.val / 3 := by
    obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
    exact h.core hi j hj₁ (lt_of_not_ge fun hm => hj₂ (hb j hj₁ hm))
  have he : (N \ B).card ≤ (range 3).card := by
    apply card_le_card_of_injOn (fun j : Fin n => j.val % 3)
    · intro j _
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro j hj k hk he
      have ha := ht _ hj
      have hb' := ht _ hk
      change j.val % 3 = k.val % 3 at he
      omega
  simpa using he

variable [NeZero n] {F : Fin m → Fin 4 → Fin n}
  {inc : Fin n → List (Fin m)} {adj : Fin n → ℕ}

def patchCheck (F : Fin m → Fin 4 → Fin n) (inc : Fin n → List (Fin m))
    (adj : Fin n → ℕ) (i : Fin n) : Bool :=
  listedOK n (adj i) && rowCheck F inc adj i && externalCheck adj i &&
    gapCheck F inc adj i && zoneCheck adj i

theorem patch_spec
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (hnod : ∀ i, (inc i).Nodup)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0)
    (hn : ∀ j, j ∈ N ↔ shares p i j)
    (hc : patchCheck F inc adj i = true) :
    PatchFacts p i S N := by
  simp only [patchCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hl,hr⟩,he⟩,hg⟩,hz⟩ := hc
  obtain ⟨hsz,hct⟩ := row_spec hp hinc hnod ha hs hn hl hr
  exact ⟨hsz, hct, external_spec hp hinc ha hn hl he, gap_spec hp hinc ha hs hn hl hg,
    fun hi _ hj => (zone_spec hp hinc ha hn hl hz hi hj).1,
    fun hi _ hj => (zone_spec hp hinc ha hn hl hz hi hj).2⟩

end TensorFrontiers.TR10.Cubic.Graph
