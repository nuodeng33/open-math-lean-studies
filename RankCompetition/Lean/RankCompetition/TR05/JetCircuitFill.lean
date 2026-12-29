module

public import RankCompetition.TR05.JetCircuitAppend

/-!
Insert all unused sources after the incoming directions have been separated.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

namespace Layout
variable (L : Layout I) {j : I}

theorem seen_drop {z z' : I → Seed A B} (he : ∀ i, z i = z' i ∨ z i = 0)
    {W : Space A B} (h : L.Seen z' j W) : L.Seen z j W := by
  have h₀ (v : B → ℝ) : outer (0:A→ℝ) v = 0 := by ext; simp [outer]
  have h₁ (u : A → ℝ) : outer u (0:B→ℝ) = 0 := by ext; simp [outer]
  have h₂ (k) : line (0:Seed A B) k = 0 := by ext; simp [line,term]
  have h₃ (k l) : shift (0:Seed A B) k l = 0 := by ext; simp [shift,outer,dx,dy]
  have h₄ (k) : dx (0:Seed A B) k = 0 := by ext; simp [dx]
  have h₅ (k) : dy (0:Seed A B) k = 0 := by ext; simp [dy]
  constructor
  · intro i k hk
    rcases he i with e | e
    · rw [e];exact h.radial i k hk
    rw [e,h₂];exact W.zero_mem
  · intro i hi
    rcases he i with e|e
    · rw [e];exact h.simple i hi
    rw [e,atom];change outer 0 0 ∈ W;rw [h₀];exact W.zero_mem
  · intro k hk v
    rcases he j with e | e
    · rw [e];exact h.hereX k hk v
    rw [e,h₄,h₀];exact W.zero_mem
  · intro k hk u
    rcases he j with e | e
    · rw [e];exact h.hereY k hk u
    rw [e,h₅,h₁];exact W.zero_mem
  · intro hj v
    rcases he j with e | e
    · rw [e];exact h.endX hj v
    rw [e];change outer 0 v ∈ W;rw [h₀];exact W.zero_mem
  · intro hj u
    rcases he j with e | e
    · rw [e];exact h.endY hj u
    rw [e];change outer u 0 ∈ W;rw [h₁];exact W.zero_mem
  · intro i hi k l hk hl
    rcases he i with e | e
    · rw [e];exact h.core i hi k l hk hl
    rw [e,h₃];exact W.zero_mem
  · intro i hi ht k hk
    rcases he i with e | e
    · rw [e];exact h.sendX i hi ht k hk
    rw [e,h₄,h₀];exact W.zero_mem
  intro i hi ht k hk
  rcases he i with e | e
  · rw [e];exact h.sendY i hi ht k hk
  rw [e,h₅,h₁];exact W.zero_mem

variable [Fintype A] [Fintype B]

theorem fill (z : I → Seed A B) (S : Finset I) (hz : ∀ i ∈ S, z i = 0)
    (hd : d ≤ finrank ℝ (L.least z j))
    (hw : d + ∑ i ∈ S, L.size i ≤ Fintype.card A * Fintype.card B) :
    ∃ t : I → Seed A B, d + ∑ i ∈ S, L.size i ≤ finrank ℝ (L.least t j) ∧
      ∀ i ∉ S, t i = z i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨z,by simpa,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at hw ⊢
    obtain ⟨y,hy,he⟩ := ih (fun i h => hz i (mem_insert_of_mem h)) (by omega)
    obtain ⟨U,hu,hk⟩ := smaller _ hy
    obtain ⟨v,hv⟩ := free_choice U (L.s i) (L.extra i) (by change finrank ℝ U + L.size i ≤ _;omega)
    let t := Function.update y i v
    have hl := L.smallest t j
    have h : L.least y j ≤ L.least t j := by
      have he' (k) : y k = t k ∨ y k = 0 := by
        by_cases hh : k=i
        · subst k;exact Or.inr ((he i hi).trans (hz i (mem_insert_self ..)))
        exact Or.inl (Function.update_of_ne hh v y).symm
      exact fun _ hx => hx _ (L.seen_drop he' hl)
    have he' : t i = v := Function.update_self ..
    refine ⟨t,?_,?_⟩
    · have hh := hv _ (hu.trans h) (by rw [← he']; exact hl.radial i)
        (by rw [← he']; exact hl.simple i)
      rw [hk] at hh
      exact le_trans (by rw [← add_assoc,add_right_comm]; rfl) hh
    intro k hk'
    rw [mem_insert] at hk'
    rw [show t k = y k from Function.update_of_ne (by tauto) _ _,he k (by tauto)]

end Layout

end Circuit

end RankCompetition.TR05.Jet
