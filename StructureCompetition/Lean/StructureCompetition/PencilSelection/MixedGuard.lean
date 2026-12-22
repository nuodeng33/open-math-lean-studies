module

public import StructureCompetition.PencilSelection.SquareRows

/-!
# The determinant vanishes on every guarded mixed history

PAIR-OBSTRUCTION.md §3, equations (5) and (6). Terms of cap twelve
with zero eleventh row do not change the seven entries. This
includes both the lower readout and the quartic times the square
correction. No bound on any representative of the prefix is needed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {F G H S Q L P : ℝ[X]} {γ b : ℝ}

theorem readOdd_eq (h : G-P ∈ alignedRows 3 0) : readOdd G = readOdd P := by
  have hd : (G-P).natDegree ≤ 12 := (aligned_iff.mp h).1
  have he (n : ℕ) (hn : 12 < n) : G.coeff n = P.coeff n := by
    rw [← sub_eq_zero,← coeff_sub,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)]
  have hc : (G-P).coeff 11 = 0 := by
    simpa only [mul_zero,zero_mul] using (aligned_iff.mp h).2
  rw [coeff_sub,sub_eq_zero] at hc
  rw [readOdd,readOdd,he 18 (by decide),he 17 (by decide),he 16 (by decide),
    he 15 (by decide),he 14 (by decide),he 13 (by decide),hc]

theorem MixedShape.square_low (h : MixedShape F G H S Q L γ b) :
    G-(H*H)*Q ∈ alignedRows 3 0 := by
  convert (alignedRows 3 0).add_mem h.low
    (aligned_mul (i := 2) (j := 1) (by decide) (by decide) h.square h.lower.1) using 1
  ring

theorem MixedShape.read (h : MixedShape F G H S Q L γ b) :
    readOdd G = (readHalf H).squared.timesQ (Q.coeff 2) (Q.coeff 1) (Q.coeff 0) := by
  rw [readOdd_eq h.square_low,h.octic.square.read_quartic h.lower,h.octic.read_square]

theorem MixedShape.minor_zero (h : MixedShape F G H S Q L γ b) (hs : StandardPair F G)
    (ha : ratioAt F G 6 ≠ 0) (hb : ratioAt F G 7 ≠ 0) :
    mixedMinor F G = 0 := by
  have hr := h.rows hs
  obtain ⟨h₁,h₂⟩ := hr.parameters ha hb
  dsimp only [mixedMinor]
  rw [h.read,h₁,h₂]
  exact hr.minor ha hb ((readHalf H).restriction _ _ _) _ _

theorem SixPair.mixed_zero {V : Reg} {A : SixPair V} (ht : A.prefixData.T.height = 16)
    (hd : A.serial) (hf : F ∈ A.output) (hg : G ∈ A.output)
    (hs : StandardPair F G) (hc : F.coeff 23 = 0)
    (ha : ratioAt F G 6 ≠ 0) (hb : ratioAt F G 7 ≠ 0) :
    mixedMinor F G = 0 := by
  obtain ⟨_,_,_,_,_,_,h⟩ := SixPair.mixed ht hd hf hg hs hc
  exact h.minor_zero hs ha hb

end
end StructureCompetition.PencilSelection
