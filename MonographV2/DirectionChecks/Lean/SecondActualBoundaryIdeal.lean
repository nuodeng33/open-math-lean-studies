module
public import SecondPoleLinkPeakDirectionRequirements
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Field.ZMod

/-! Passing from the field test to the ideal of the original packed rows. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem unit_of_excludes {n fuel : ℕ} {rows : List ℕ} (h : excludes n fuel rows) :
    (1 : MvPolynomial (Fin n) (ZMod 31)) ∈ rawIdeal 31 n fuel rows := by
  let P := MvPolynomial (Fin n) (ZMod 31)
  let J := rawIdeal 31 n fuel rows
  by_contra h1
  have hn : J ≠ ⊤ := by
    intro h2
    apply h1
    change (1 : P) ∈ J
    rw [h2]
    exact Submodule.mem_top
  obtain ⟨I,hm,hi⟩ := Ideal.exists_le_maximal J hn
  let : I.IsMaximal := hm
  let F := P ⧸ I
  let : Field F := Ideal.Quotient.field I
  let x : ℕ → F := fun j =>
    if hj : j < n then Ideal.Quotient.mk I (MvPolynomial.X ⟨j, hj⟩) else 0
  have hx : (fun j : Fin n => x j.val) =
      fun j : Fin n => Ideal.Quotient.mk I (MvPolynomial.X j) := by
    funext j; simp [x, j.isLt]
  have ha : MvPolynomial.aeval (fun j : Fin n => Ideal.Quotient.mk I (MvPolynomial.X j)) =
      Ideal.Quotient.mkₐ (ZMod 31) I := by
    ext j; simp
  apply h x
  intro t ht
  rw [←aeval_spolyToMvPoly (p:=31) n x,hx,ha]
  change Ideal.Quotient.mk I (spolyToMvPoly 31 n (unpackSPoly fuel t))=0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hi (Ideal.subset_span ⟨t,ht,rfl⟩))

#print axioms unit_of_excludes
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
