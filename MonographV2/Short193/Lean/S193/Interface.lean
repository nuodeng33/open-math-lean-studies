module
public import S193.Original
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System193
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

/- The final proof supplies four ordinary rows. Membership and the
   consequence for arbitrary commutative algebras are both explicit. -/
structure FourRows : Prop where
  b : Good s (B^3470)
  w : Good s (B^3478)
  g : Good s (B^3477)
  r : Good s (B^3473)

theorem project_b (h : FourRows) : (MvPolynomial.X (⟨10, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  have witness8682 : NodeZeroSound 31 11 2502 orig 0x10000000000000001 := Packet.recover 0x10000000000000001 3470 1 (by decide +kernel) (by decide +kernel) h.b
  have hh := segmented_vars_mem_ideal 31 11 2502 10008 orig [unpackSPoly 2502 0x10000000000000001] [([(1125899906842624,1)],[(0,1)])] witness8682 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using hh
#print axioms project_b

theorem project_w (h : FourRows) : (MvPolynomial.X (⟨9, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  have witness8683 : NodeZeroSound 31 11 2502 orig 0x800000000000001 := Packet.recover 0x800000000000001 3478 1 (by decide +kernel) (by decide +kernel) h.w
  have hh := segmented_vars_mem_ideal 31 11 2502 10008 orig [unpackSPoly 2502 0x800000000000001] [([(35184372088832,1)],[(0,1)])] witness8683 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using hh
#print axioms project_w

theorem project_g (h : FourRows) : (MvPolynomial.X (⟨8, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  have witness8684 : NodeZeroSound 31 11 2502 orig 0x40000000000001 := Packet.recover 0x40000000000001 3477 1 (by decide +kernel) (by decide +kernel) h.g
  have hh := segmented_vars_mem_ideal 31 11 2502 10008 orig [unpackSPoly 2502 0x40000000000001] [([(1099511627776,1)],[(0,1)])] witness8684 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using hh
#print axioms project_g

theorem project_r (h : FourRows) : (MvPolynomial.X (⟨7, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  have witness8685 : NodeZeroSound 31 11 2502 orig 0x2000000000001 := Packet.recover 0x2000000000001 3473 1 (by decide +kernel) (by decide +kernel) h.r
  have hh := segmented_vars_mem_ideal 31 11 2502 10008 orig [unpackSPoly 2502 0x2000000000001] [([(34359738368,1)],[(0,1)])] witness8685 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using hh
#print axioms project_r

theorem original_vanishing (h : FourRows) {K : Type} [CommRing K] [Algebra (ZMod 31) K] (x : ℕ → K)
    (hrows : ∀ u ∈ orig.take 11, evalSPoly 11 x (unpackSPoly 2502 u)=0) :
    x 10=0 ∧ x 9=0 ∧ x 8=0 ∧ x 7=0 :=
  MultiplicationBudget.BReflection.TransferWide.Reduction.Case193.no_direction x hrows (project_b h) (project_w h) (project_g h) (project_r h)
#print axioms original_vanishing
end MultiplicationBudget.BReflection.TransferWide.System193
