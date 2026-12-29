module

public import LogRank.SlotMenuWitness

/-! Use the monograph's finite closed-cover theorem on each proposed list, then take the infimum over all real masks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StructureCompetition SlotMove
variable {D T : Type} {s t ε Γ : ℝ} {j : ℕ}

open SlotDual SlotMix

theorem selected {Z : Type*} [Finite Z] [Nonempty Z]
    (L : Z → Members n k) (hn : 16 ≤ n) (hk : j*k ≤ letters n)
    (hj : 1 ≤ j) (ht : 0 ≤ t) :
    3/4 - t/(2*(letters n:ℝ)) ≤ W (fun z => attainable t (L z)) (target n) j := by
  by_contra! h
  obtain ⟨T,_,hc,hcover⟩ :=
    (W_le_iff_closed_nbhd_cover (fun z => attainable t (L z)) (compact n) (inhabited n) hj
      (W (fun z => attainable t (L z)) (target n) j)).mp le_rfl
  obtain ⟨F,hF,he⟩ := simultaneous hn hk (T.image L) (card_image_le.trans hc)
  obtain ⟨z,hz,hd⟩ := Set.mem_iUnion₂.mp (hcover hF)
  exact h.not_ge ((he (L z) (mem_image_of_mem L hz) t ht).trans hd)

theorem subfamily (C : Finset (Members n k)) (hc : C.Nonempty)
    (hd : C.card ≤ j) (t : ℝ) :
    W (fun z : ↥C => attainable t z.val) (target n) j ≤
      menuErr (attainable t) (target n) C hc := by
  let S := fun z : ↥C => attainable t z.val
  have : Nonempty ↥C := hc.to_subtype
  have hh : (univ : Finset ↥C).card ≤ j := by simpa using hd
  apply (W_le_menuErr S (compact n) (inhabited n) _ univ_nonempty hh).trans
  apply (menuErr_le_iff _ (inhabited n) _ _ _ (compact n)).mpr
  intro F hF
  apply le_trans _ (menuPointErr_le_menuErr (attainable t) (compact n) C hc hF)
  apply Finset.le_inf'
  intro z hz
  exact Finset.inf'_le (f := fun z => strategyErr S z F) (mem_univ (⟨z,hz⟩ : ↥C))

/-- The outer family includes all real masks and is not assumed finite.
No attainment assumption on its infimum is needed. -/
theorem lower (hn : 16 ≤ n) (hk : j*k ≤ letters n)
    (hj : 1 ≤ j) (ht : 0 ≤ t) :
    3/4 - t/(2*(letters n:ℝ)) ≤ cost n k t j := by
  apply le_csInf (W_set_nonempty (fun z : Members n k => attainable t z) (target n) hj)
  rintro _ ⟨C,hc,hd,rfl⟩
  have : Nonempty ↥C := hc.to_subtype
  exact (selected (fun z : ↥C => z.val) hn hk hj ht).trans (subfamily C hc hd t)

end LogRank.SlotMenu
