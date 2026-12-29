module

public import RankCompetition.TR05.JetCircuitFresh
public import RankCompetition.TR05.JetCircuitView

/-!
Appending a whole source to an arbitrary subspace. Only its radial contributions are needed.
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

open RankCompetition.TR05.Confluence

variable [Fintype A] [Fintype B] {W : Space A B}

theorem grow (U : Space A B) (n : ℕ)
    (hd : finrank ℝ U + n ≤ Fintype.card A * Fintype.card B) :
    ∃ (z : Seed A B) (V : Space A B), finrank ℝ V = finrank ℝ U + n ∧
      ∀ W : Space A B, U ≤ W → (∀ k < n, line z k ∈ W) → V ≤ W := by
  obtain ⟨z,hz⟩ := free_grid U n hd
  let T := adjoin U.subtype (range n) (line z)
  refine ⟨z,T.range,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (show Function.Injective T from hz),
      finrank_prod,finrank_pi,Fintype.card_coe,card_range]
  rintro W hw hl _ ⟨⟨v,c⟩,rfl⟩
  change v.val + ∑ j : ↥(range n), c j • line z j.val ∈ W
  exact W.add_mem (hw v.property)
    (W.sum_mem (fun j _ => W.smul_mem _ (hl _ (mem_range.mp j.property))))

theorem free_choice (U : Space A B) (n : ℕ) (e : Bool)
    (hd : finrank ℝ U + (n+if e then 1 else 0) ≤ Fintype.card A * Fintype.card B) :
    ∃ z : Seed A B, ∀ W : Space A B, U ≤ W → (∀ k < n, line z k ∈ W) →
      (e = true → atom z ∈ W) →
      finrank ℝ U + (n+if e then 1 else 0) ≤ finrank ℝ W := by
  obtain ⟨z,V,hv,hw⟩ := grow U n (by split at hd <;> omega)
  cases e
  · exact ⟨z,fun W hu h _ => hv.ge.trans (Submodule.finrank_mono (hw W hu h))⟩
  change finrank ℝ U + (n+1) ≤ _ at hd
  obtain ⟨a,b,h⟩ := missing V (by omega)
  refine ⟨(z.1,basisPoint a,basisPoint b),fun W hu hl ht => ?_⟩
  have h₁ := hw W hu hl
  have h₂ : unitCell a b ∈ W := by rw [← at_cell]; exact ht rfl
  have h₃ : V < W := lt_of_le_not_ge h₁ (fun ht => h (ht h₂))
  have := Submodule.finrank_lt_finrank_of_lt h₃
  change finrank ℝ U + (n+1) ≤ _
  omega

namespace Layout

variable (L : Layout I)

def least (z : I → Seed A B) (j : I) : Space A B where
  carrier := {f | ∀ W, L.Seen z j W → f ∈ W}
  zero_mem' := fun W _ => W.zero_mem
  add_mem' := fun h g W hw => W.add_mem (h W hw) (g W hw)
  smul_mem' := fun c _ h W hw => W.smul_mem c (h W hw)

omit [Fintype A] [Fintype B] in
theorem smallest (z : I → Seed A B) (j : I) : L.Seen z j (L.least z j) where
  radial := fun i k h _ hw => hw.radial i k h
  simple := fun i h _ hw => hw.simple i h
  hereX := fun k h v _ hw => hw.hereX k h v
  hereY := fun k h u _ hw => hw.hereY k h u
  endX := fun h v _ hw => hw.endX h v
  endY := fun h u _ hw => hw.endY h u
  core := fun i ht k l hk hl _ hw => hw.core i ht k l hk hl
  sendX := fun i he ht k hk _ hw => hw.sendX i he ht k hk
  sendY := fun i he ht k hk _ hw => hw.sendY i he ht k hk

end Layout

end Circuit

end RankCompetition.TR05.Jet
