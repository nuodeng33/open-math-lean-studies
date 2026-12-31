import PolarJetIdeal

namespace PolarJet

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def multiples (J : Ideal R) (V : Type*) [AddCommGroup V] [Module R V] :=
  J • (⊤ : Submodule R V)

theorem generated {J : Ideal R} {a : R} (ha : a ∈ J) (x : V) :
    a • x ∈ multiples J V :=
  Submodule.smul_mem_smul ha Submodule.mem_top

theorem next_layer (J : Ideal R) (r : ℕ) :
    multiples (J^(r+1)) V = J • multiples (J^r) V := by
  unfold multiples
  rw [pow_succ',← Submodule.smul_assoc]
  rfl

theorem lowering (D : R →+ V)
    (leibniz : ∀ x y, D (x*y) = x • D y + y • D x) (J : Ideal R)
    (r : ℕ) (a : R) (ha : a ∈ J^(r+1)) : D a ∈ multiples (J^r) V := by
  induction r generalizing a with
  | zero =>
    rw [pow_zero]
    simpa using (generated (J := (1 : Ideal R)) (a := 1)
      (show (1 : R) ∈ (1 : Ideal R) by simp) (D a))
  | succ r ih =>
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [leibniz]
      apply (multiples (J^(r+1)) V).add_mem
      · rw [next_layer]
        exact Submodule.smul_mem_smul hx (ih y hy)
      · exact generated hy (D x)
    · intro x y hx hy
      rw [map_add]
      exact (multiples (J^(r+1)) V).add_mem hx hy

end PolarJet
