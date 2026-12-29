module

public import RankCompetition.TR05.JetRowCost

/-!
Assign freely chosen initial rows to whole blocks, reserving the first available row for a shorter block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
variable {J I : Type} [DecidableEq J] [Fintype I] [Fintype J]

theorem assign (v : J → ℕ) (h : Fintype.card I ≤ ∑ a, v a) :
    ∃ c : I → J, ∀ a, (fiber c a).card ≤ v a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Σ a : J, Fin (v a)) from by
      simpa only [Fintype.card_sigma,Fintype.card_fin] using h)
  let c := fun i => (e i).1
  refine ⟨c,fun a => ?_⟩
  have he (i : ↥(fiber c a)) : (e i).1 = a := (mem_filter.mp i.property).2
  let f (i : ↥(fiber c a)) : Fin (v a) := (e i).2.cast (congrArg v (he i))
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    refine Sigma.ext ((he x).trans (he y).symm) ?_
    have h' : (e x).2.val = (e y).2.val := congrArg Fin.val h
    exact (Fin.heq_ext_iff (by rw [he x,he y])).mpr h'
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi

variable {n s f : ℕ}

def widths (n s : ℕ) : Option (Fin f) → ℕ
  | none => s
  | some _ => n

theorem widths_sum : (∑ i : Option (Fin f), widths n s i) = s + f*n := by
  rw [Fintype.sum_option]
  simp [widths]

def assignRows (hs : 0 < s) (hn : s ≤ n) (c : Fin f → Fin n) :
    Placement (widths (f:=f) n s) (Fin n) where
  home
    | none => ⟨0,hs.trans_le hn⟩
    | some i => c i
  row
    | none => Fin.castLEEmb hn
    | some i => (Equiv.swap (⟨0,hs.trans_le hn⟩ : Fin n) (c i)).toEmbedding
  first := by
    intro i
    cases i with
    | none => exact fun _ h => Fin.ext h
    | some i =>
      intro j hj
      obtain rfl : j = (⟨0,hs.trans_le hn⟩ : Fin n) := Fin.ext hj
      exact Equiv.swap_apply_left ..

end RankCompetition.TR05.Jet
