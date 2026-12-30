import HaloProject
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable [FiniteDimensional k A]

theorem rank_over (P : Ideal (Mirror k A)) :
    dimK k (head P) + finrank k (fringe P) = dimK k P := by
  have h := map_rank piA (P.restrictScalars k)
  rw [first_kernel] at h
  have hf := map_rank upD (fringe P)
  have hz : LinearMap.ker (upD (k:=k) (A:=A))=⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    rw [←d_right x,show upD x=0 from hx,map_zero]
  rw [hz,inf_bot_eq,finrank_bot,add_zero] at hf
  rw [hf] at h
  exact h

theorem rank_at (m : Ideal A) (P : Ideal (Mirror k A)) :
    need k (gate k m) P + finrank k (fringe (gate k m • P)) =
    need k m (head P) + finrank k (fringe P) := by
  have h1 := rank_over P
  have h2 := rank_over (gate k m • P)
  rw [first_product,head_has] at h2
  have h3 := total k (gate k m) P
  have h4 := total k m (head P)
  omega

end Mirror
end
end Sections
