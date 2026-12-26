module

public import TensorFrontiers.TR10.Cubic.Upper.Check.Build

/-! The integer triple product detects all three required entries of the core. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR10.Cubic.Upper.Check

variable {n m : ℕ} {f b : Edges n} {near : Near n}
    {F : Faces n m} {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

theorem cup_eq (F : Faces n m) (f : Edges n) :
    ((∑ u, cupTerm F f u : ℤ) : ℂ) =
      edgeCup tag F (primaryEdge f 0) (primaryEdge f 1) (primaryEdge f 2) := by
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  have ho : all4 (fun i => decide (12 ≤ (F u i).val)) = true ↔ ordinary tag (F u) := by
    simp [all4_ok,ordinary,unmarked]
  by_cases h : ordinary tag (F u)
  · simp [cupTerm,ho,h,det,path,vol,chain,primaryEdge]
    ring
  simp [cupTerm,ho,h]

theorem cup_ne (h : (∑ u, cupTerm F f u) ≠ 0) :
    edgeCup tag F (primaryEdge f 0) (primaryEdge f 1) (primaryEdge f 2) ≠ 0 := by
  rw [← cup_eq]
  exact_mod_cast h

variable (hn : 12 ≤ n) (hc : Circuits θ F p c) (hb : cubes c p = 0)
    (hs : FullKernel θ p) (hv : ∀ u, valid F f b near u = true)

theorem readout (i : Fin 3) :
    let D := build hn hc hb hs hv
    D.H (corners hn 0 i) (corners hn 1 0) (corners hn 2 0) =
      ∑ u, c u * D.A u (corners hn 0 i) * D.A u (corners hn 1 0) * D.A u (corners hn 2 0) :=
  (build hn hc hb hs hv).readout (marked hn 0 i) (marked hn 1 0)
    (marked hn 2 0) (by decide) (by decide)

theorem nonzero (hp : (∑ u, cupTerm F f u) ≠ 0) (i : Fin 3) :
    (build hn hc hb hs hv).H (corners hn 0 i) (corners hn 1 0) (corners hn 2 0) ≠ 0 :=
  (build hn hc hb hs hv).nonzero (marked hn 0 i) (marked hn 1 0)
    (marked hn 2 0) (by decide) (by decide) (det_ne hn i) (cup_ne hp)

end TensorFrontiers.TR10.Cubic.Upper.Check
