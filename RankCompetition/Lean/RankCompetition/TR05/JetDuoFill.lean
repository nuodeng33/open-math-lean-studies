module

public import RankCompetition.TR05.JetDuoCombined

/-!
Complete the radial lists of unused jets without changing any previously selected directions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

namespace Data

variable (D : Data I) {j : I}

theorem drop {z z' : Key I → Seed A B} (he : ∀ i, z i = z' i ∨ z i = 0)
    {W : Space A B} (h : D.View z' j W) : D.View z j W := by
  have h₀ (v : B → ℝ) : outer (0:A→ℝ) v = 0 := by ext; simp [outer]
  have h₁ (u : A → ℝ) : outer u (0:B→ℝ) = 0 := by ext; simp [outer]
  have h₂ (k) : line (0:Seed A B) k = 0 := by ext; simp [line,term]
  have h₃ (k l) : shift (0:Seed A B) k l = 0 := by ext; simp [shift,outer,dx,dy]
  have h₄ (k) : dx (0:Seed A B) k = 0 := by ext; simp [dx]
  have h₅ (k) : dy (0:Seed A B) k = 0 := by ext; simp [dy]
  have he' (i p : Key I) k l (hu : outer (dx (z' i) k) (dy (z' p) l) ∈ W) :
      outer (dx (z i) k) (dy (z p) l) ∈ W := by
    rcases he i with e|e
    · rcases he p with u|u
      · rwa [e,u]
      rw [u,h₅,h₁];exact W.zero_mem
    rw [e,h₄,h₀];exact W.zero_mem
  constructor
  · intro i k hk
    rcases he i with e | e
    · rw [e];exact h.base i k hk
    rw [e,h₂];exact W.zero_mem
  · intro i hi k hk v
    rcases he i with e | e
    · rw [e];exact h.selfX i hi k hk v
    rw [e,h₄,h₀];exact W.zero_mem
  · intro i hi k hk u
    rcases he i with e | e
    · rw [e];exact h.selfY i hi k hk u
    rw [e,h₅,h₁];exact W.zero_mem
  · intro i hi k l hk hl
    rcases he i with e | e
    · rw [e];exact h.move i hi k l hk hl
    rw [e,h₃];exact W.zero_mem
  · exact fun i hi k hk l hl => he' _ _ _ _ (h.pq i hi k hk l hl)
  exact fun i hi k hk l hl => he' _ _ _ _ (h.qp i hi k hk l hl)

variable [Fintype A] [Fintype B]

theorem fill (z : Key I → Seed A B) (S : Finset (Key I)) (hz : ∀ i ∈ S, z i = 0)
    (hd : d ≤ finrank ℝ (D.least z j))
    (hw : d + ∑ i ∈ S, D.len i ≤ Fintype.card A * Fintype.card B) :
    ∃ t : Key I → Seed A B, d + ∑ i ∈ S, D.len i ≤ finrank ℝ (D.least t j) ∧
      ∀ i ∉ S, t i = z i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨z,by simpa,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at hw ⊢
    obtain ⟨y,hy,he⟩ := ih (fun i h => hz i (mem_insert_of_mem h)) (by omega)
    obtain ⟨U,hu,hk⟩ := smaller _ hy
    obtain ⟨v,V,hV,hv⟩ := grow U (D.len i) (by omega)
    let t := Function.update y i v
    have hl := D.smallest t j
    have h : D.least y j ≤ D.least t j := by
      have he' (k) : y k = t k ∨ y k = 0 := by
        by_cases hh : k=i
        · subst k;exact Or.inr ((he i hi).trans (hz i (mem_insert_self ..)))
        exact Or.inl (Function.update_of_ne hh v y).symm
      exact fun _ hx => hx _ (D.drop he' hl)
    have he' : t i = v := Function.update_self ..
    refine ⟨t,?_,?_⟩
    · have hh := Submodule.finrank_mono (hv _ (hu.trans h) (by rw [← he']; exact hl.base i))
      rw [hV] at hh
      rw [hk] at hh
      exact le_trans (by rw [← add_assoc,add_right_comm]) hh
    intro k hk'
    rw [mem_insert] at hk'
    rw [show t k = y k from Function.update_of_ne (by tauto) _ _,he k (by tauto)]

end Data

end Duo

end RankCompetition.TR05.Jet
