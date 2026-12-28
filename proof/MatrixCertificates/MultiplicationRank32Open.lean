module

public import MatrixCertificates.MultiplicationRank32Membership
public import MatrixCertificates.MultiplicationRank32Cert16
public import MatrixCertificates.MultiplicationRank32Cert20
public import MatrixCertificates.MultiplicationRank32Cert24

@[expose] public section

namespace MultiplicationBudget.Rank32
open Filter Topology
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

private theorem all_units (s : Shape) : IsUnit (jac s (ZMod 101)).det :=
  @Shape.rec (fun a=>IsUnit (jac a (ZMod 101)).det) C16.unit C20.unit C24.unit s

/-- Each surviving six-product family covers a real neighborhood in 33 sampled evaluations. -/
theorem all_sample_images_open (s : Shape) : Set.range (samples s) ∈ 𝓝 (samples s 0) :=
  open_of_modular s (all_units s)

/-- The actual monomial coefficient images each contain a nonempty Euclidean neighborhood. -/
theorem all_coefficient_images_open (s : Shape) : Set.range (coordinates s) ∈ 𝓝 (coordinates s 0) :=
  coefficients_open_of_modular s (all_units s)
end MultiplicationBudget.Rank32

#print axioms MultiplicationBudget.Rank32.all_coefficient_images_open
