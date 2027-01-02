import NodeGysinMain

noncomputable section
open PowerSeries
namespace NodeGysin

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Pushed geometric plane class expressed by the finite excess sum.
    No formal power series division in the target and no restrictions on torsion. -/
theorem transfer_all
    (M : Bundle R S) (H : M.Flag) (N : Bundle R T) (plane : T)
    (vSeg : N.seg = H.segV) (vUnit : coeff 0 N.seg = 1) (span : N.Spans)
    (excess : N.push plane = M.push (∑ p ∈ Finset.antidiagonal (H.r + M.d),
      (-1 : S) ^ p.1 * coeff p.1 H.U * M.ξ ^ p.2))
    (primitive : (2 * plane - N.ξ ^ (H.r + N.d)) * N.ξ = 0) :
    let q := 2 * plane - N.ξ ^ (H.r + N.d)
    let topR := coeff H.r H.cR
    N.push q = (-1 : R) ^ (H.r + M.d) * topR ∧
      (q = 0 ↔ topR = 0) ∧
      (∀ f : R → ℤ, Set.range (fun z : T => f (N.push (z * q))) =
        Set.range (fun z : R => f (z * topR))) ∧
      ∀ f : R → ℚ, (∀ z : T, f (N.push (z * q)) = 0) ↔ ∀ z : R, f (z * topR) = 0 := by
  rw [← top_sum] at excess
  let g : Geometry M H N := ⟨vSeg, vUnit, span, plane, excess, primitive⟩
  exact ⟨g.formula, g.betti, g.tests, g.numerical⟩

end NodeGysin
