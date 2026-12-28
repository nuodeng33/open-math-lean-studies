module

public import LogRank.ProbePatterns

/-! Some side has every word covered by a basis test. Multiplying
the number of tests by their capacity gives the obstruction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Probes

open Finset Address Selector
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
  {n q s d m r : ℕ}
variable {H : K → Finset (J ⊕ Point n q)}

omit [Fintype K] [Fintype J] in
theorem one_side {a : Fin m → K} (h : HitList H graph a) :
    ∃ b, ∀ w, ∃ i, w ∈ bag H (a i) b := by
  by_cases hf : ∀ w, ∃ i, w ∈ bag H (a i) false
  · exact ⟨false,hf⟩
  push Not at hf
  obtain ⟨u,hu⟩ := hf
  refine ⟨true,fun v => ?_⟩
  rcases h.2 _ _ (apart u v) with ⟨i,hi⟩|⟨i,hi⟩
  · exact False.elim (hu i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

omit [Fintype J] in
theorem volume {a : Fin m → K} (h : HitList H graph a)
    (hs : (bitMatrix (matchesAt (addr graph) H)).rank < 2^(s+1)) :
    q^n ≤ m*s^n := by
  obtain ⟨b,hb⟩ := one_side h
  have he : (univ : Finset (Word n q)) ⊆ univ.biUnion (fun i => bag H (a i) b) := by
    intro w _
    obtain ⟨i,hi⟩ := hb w
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have hv := ((card_le_card he).trans card_biUnion_le).trans
    (sum_le_card_nsmul _ _ (s^n) (fun i _ => capacity hs _ _))
  simpa [Word,Fintype.card_fun] using hv

variable [NeZero q] {c : Point n q ↪ (J → Bool)}

theorem tradeoff (h : Describes graph (addr graph) (gates (read c) (word c)) H)
    (hs : (bitMatrix (matchesAt (addr graph) H)).rank < 2^(s+1)) :
    q^n ≤ (bitMatrix (failures (gates (read c) (word c)) H)).rank * s^n := by
  obtain ⟨m,hm,a,ha⟩ := bill h
  exact (volume ha hs).trans (Nat.mul_le_mul_right _ hm)

end LogRank.Contexts.Probes
