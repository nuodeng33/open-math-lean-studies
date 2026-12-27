module
public import Bndry195.Block02
@[expose] public section
namespace MultiplicationBudget.BReflection.Bndry195
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem sameKey (n k i z : ℕ) :
    TransferWide.mkeyToMvPolyAux 31 n k i z = mkeyToMvPolyAux 31 n k i z := by
  induction k generalizing i z with
  | zero => simp only [TransferWide.mkeyToMvPolyAux, mkeyToMvPolyAux]
  | succ k ih =>
    simp only [TransferWide.mkeyToMvPolyAux, mkeyToMvPolyAux, ih]

theorem samePolynomial (n : ℕ) (ps : List (ℕ × ℕ)) :
    TransferWide.spolyToMvPoly 31 n ps = spolyToMvPoly 31 n ps := by
  induction ps with
  | nil => simp only [TransferWide.spolyToMvPoly, spolyToMvPoly]
  | cons a ps ih =>
    obtain ⟨m,c⟩ := a
    simp only [TransferWide.spolyToMvPoly, spolyToMvPoly, TransferWide.mkeyToMvPoly,
      mkeyToMvPoly, sameKey, ih]


theorem one_row : TransferWide.NodeZeroSound 31 7 2502 packedRows 1 :=
  TransferWide.Packet.recover 1 44 1 (by decide +kernel) (by decide +kernel) p1090

theorem wide_unit : (1 : MvPolynomial (Fin 7) (ZMod 31)) ∈ Ideal.span
    {g | ∃ raw ∈ packedRows, g = TransferWide.spolyToMvPoly 31 7 (TransferWide.unpackSPoly 2502 raw)} :=
  TransferWide.segmented_one_mem_ideal 31 7 2502 10008 packedRows
    [TransferWide.unpackSPoly 2502 1] [(0,1)] one_row (by decide +kernel)

theorem unit : (1 : MvPolynomial (Fin 7) (ZMod 31)) ∈
    Ideal.span {g | ∃ raw ∈ rows, g=spolyToMvPoly 31 7 (unpackSPoly 2502 raw)} := by
  have hle : Ideal.span
      {g | ∃ raw ∈ packedRows, g = TransferWide.spolyToMvPoly 31 7 (TransferWide.unpackSPoly 2502 raw)} ≤
      rawIdeal 31 7 2502 rows := by
    unfold rawIdeal
    apply Ideal.span_mono
    rintro g ⟨u, hu, rfl⟩
    have hm : TransferWide.unpackSPoly 2502 u ∈ packedRows.map (TransferWide.unpackSPoly 2502) :=
      List.mem_map_of_mem hu
    rw [decoded] at hm
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hm
    exact ⟨v,hv,by rw [e,samePolynomial]⟩
  exact hle wide_unit

#print axioms one_row
#print axioms wide_unit
#print axioms unit
end MultiplicationBudget.BReflection.Bndry195
