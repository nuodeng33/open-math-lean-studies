import MatrixCertificates.MultiplicationLocal
import MatrixCertificates.MultiplicationRank

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace MultiplicationBudget.Chart

open Filter Topology

private theorem lift_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ)
    (h : ((Int.castRingHom (ZMod 101)).mapMatrix A).det ≠ 0) :
    ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0 := by
  rw [← RingHom.map_det] at h ⊢
  change (A.det : ℝ) ≠ 0
  exact_mod_cast (show A.det ≠ 0 by intro e; apply h; rw [e,map_zero])

private theorem lift_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (B : Matrix ι ι ℝ) (C : Matrix ι ι (ZMod 101))
    (hb : (Int.castRingHom ℝ).mapMatrix A = B)
    (hc : (Int.castRingHom (ZMod 101)).mapMatrix A = C) (hu : IsUnit C.det) : B.det ≠ 0 := by
  letI : Fact (1 < (101:ℕ)) := ⟨by decide⟩
  subst B
  apply lift_det A
  simpa only [hc] using hu.ne_zero

theorem jacobian_det_ne_zero : (sampleJac ℝ).det ≠ 0 :=
  lift_three (ι := Fin 33) (sampleJac ℤ) (sampleJac ℝ) (sampleJac (ZMod 101))
    (sampleJac_map (Int.castRingHom ℝ)) (sampleJac_map (Int.castRingHom (ZMod 101))) jac_modular_unit
/-- Real six-gate outputs contain a neighborhood of this example in their
33 sampled evaluations (unisolvent for polynomials of degree at most 32). -/
theorem sample_image_interior : Set.range sampleMap ∈ 𝓝 (sampleMap 0) :=
  sample_range_nhds jacobian_det_ne_zero

end MultiplicationBudget.Chart
#print axioms MultiplicationBudget.Chart.sample_image_interior
