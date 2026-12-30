import HaloAction
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

theorem orthogonal (P : Ideal (Mirror k A)) (m : Ideal A) :
    ∀ a ∈ head P, ∀ b ∈ mate (gate k m • P), a*b=0 := by
  intro a ha b hb
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  exact (mate_iff _ _).mp hb _ (act_outer P f m a ha)

theorem inside (P : Ideal (Mirror k A)) (m : Ideal A) :
    m • mate (gate k m • P) ≤ mate P := by
  apply Submodule.smul_le.mpr
  intro a ha b hb
  rw [mate_iff]
  intro f hf
  have hv : act a f ∈ fringe (gate k m • P) := by
    have ht := act_left (upA a) f
    rw [a_left] at ht
    rw [fringe_iff,ht]
    exact smul_mem_smul (show upA (k:=k) a ∈ gate k m from ha)
      (show upD f ∈ P from hf)
  exact (mate_iff _ _).mp hb _ hv

variable [FiniteDimensional k A]
theorem dual_size (P : Ideal (Mirror k A)) :
    finrank k (fringe P) + dimK k (mate P) = finrank k A := by
  have ht : (mate P).restrictScalars k = (fringe P).dualCoannihilator := by
    ext x
    exact (mate_iff P x).trans (mem_dualCoannihilator _).symm
  unfold dimK
  rw [ht]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

end Mirror
end
end Sections
