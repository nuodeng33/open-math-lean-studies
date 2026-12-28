module

public import StructureCompetition.SignedGluing.PairBase

/-!
# Normalization fixes a centered weak pair

SIGNED-GLUING.md §3. Use the original pair degrees and membership
in the linear span of products before computing any cubic tests.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure PairAt (P : Prefix) (f g : ℝ[X]) : Prop where
  standard : StandardPair f g
  first : f ∈ P.V*P.V
  second : g ∈ P.V*P.V

variable {P : Prefix} {f g : ℝ[X]}

theorem PairAt.unpack (h : PairAt P f g) :
    upper (packed f g) = f ∧ lower (packed f g) = g :=
  ⟨upper_packed (h.standard.deg1.trans_le (by decide)) _,
    lower_packed (h.standard.deg2.trans_le (by decide)) _⟩

theorem PairAt.fixed (h : PairAt P f g) :
    Pivotal (upper (packed f g)) (lower (packed f g)) ∧
    trialTop (packed f g) = f ∧ secondTrial (packed f g) = g := by
  have hz := coeff_eq_zero_of_natDegree_lt (h.standard.deg2.trans_lt (by decide : 20 < 24))
  have he : eraseHead f g = g := by rw [eraseHead,hz,map_zero,zero_mul,sub_zero]
  rw [trialTop,secondTrial,h.unpack.1,h.unpack.2,Pivotal,he]
  refine ⟨⟨h.standard.topF.trans_ne one_ne_zero,h.standard.topG.trans_ne one_ne_zero⟩,?_⟩
  simp [trialFirst,trialSecond,trialShift,centerShift,monicAt,he,h.standard.topF,
    h.standard.topG,square_centered h.first]

theorem PairAt.read (h : PairAt P f g) (hh : P.h ≠ 0) :
    PairWindow (packed f g) ∧ pairBase (packed f g) = P := by
  have he : pairTable (packed f g) = P.table := by
    rw [pairTable,h.fixed.2.1,h.fixed.2.2]
    exact recoveredTable_eq h.standard h.first h.second
  exact ⟨⟨h.fixed.1,by rwa [he,P.table_res]⟩,by rw [pairBase,he,Prefix.table_inverse hh]⟩

theorem ordinary_chart (h : OrdinaryPair f g) (hs : StandardPair f g) (hc : f.coeff 23 = 0) :
    ∃ P, PairAt P f g ∧ ChartPair P f g := by
  obtain ⟨P,hp,hc'⟩ := h.chart hs hc
  obtain ⟨V,A,hf,hg,ht,hd⟩ := h
  rw [A.recovery ht hd hf hg hs hc] at hp
  refine ⟨P,⟨hs,?_,?_⟩,hc'⟩
  · rw [hp]
    exact A.direct_square hd hf
  rw [hp]
  exact A.direct_square hd hg

end
end StructureCompetition.SignedGluing
