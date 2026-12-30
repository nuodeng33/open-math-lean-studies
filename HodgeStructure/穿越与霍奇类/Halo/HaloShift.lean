import HaloIdeal
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable (k)
def pushed (m I J : Ideal A) (ho : ∀ a ∈ I, ∀ b ∈ J, a*b=0) :=
  tangent k I (m • J) (fun a ha b hb => ho a ha b (Submodule.smul_le_right hb))

theorem shift (m I J : Ideal A) (ho : ∀ a ∈ I, ∀ b ∈ J, a*b=0) :
    gate k m • pushed k m I J ho ≤ tangent k I J ho := by
  apply Submodule.smul_le.mpr
  intro x hx y hy
  refine ⟨I.mul_mem_left (piA x) hy.1,?_⟩
  intro t ht
  have ht' : piA x * t ∈ m • J := smul_mem_smul (show piA x ∈ m from hx) ht
  rw [smul_eq_mul,next_mul,hy.2 _ ht',ho _ hy.1 _ ht,map_zero,add_zero]

variable [FiniteDimensional k A]
theorem gain (m I J : Ideal A) (ho : ∀ a ∈ I, ∀ b ∈ J, a*b=0) :
    need k m I + need k m J ≤ need k (gate k m) (pushed k m I J ho) := by
  have hw := rank_at m (pushed k m I J ho)
  have hz := Submodule.finrank_mono
    (show fringe (gate k m • pushed k m I J ho) ≤ fringe (tangent k I J ho)
     from fun _ h => shift k m I J ho h)
  unfold pushed at *
  rw [fringe_tangent] at hz
  rw [fringe_tangent,head_tangent] at hw
  have hp := Subspace.finrank_add_finrank_dualAnnihilator_eq (J.restrictScalars k)
  have hq := Subspace.finrank_add_finrank_dualAnnihilator_eq ((m • J).restrictScalars k)
  have hj := total k m J
  unfold dimK at hj
  omega

end Mirror
end
end Sections
