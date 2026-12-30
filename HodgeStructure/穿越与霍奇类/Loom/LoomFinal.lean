import LoomGap
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]
variable (e : Bool) (n : ℕ)

theorem all_weights (K : Type*) [Field K] (c d : ℕ) :
    IsGreatest {r | ∃ u v, exactJet (copies3 K e n) u v ∧ c*u+d*v=r}
      (2 * (c*(3*n)+d*(3*n))-min c d * (3*n)) := by
  constructor
  · obtain ⟨u,v,h,he⟩ := rank_exact (copies3 K e n) c d
    rw [common_rank3,copies3_size] at he
    exact ⟨u,v,h,Nat.eq_sub_of_add_eq he⟩
  · rintro r ⟨u,v,h,rfl⟩
    have ht := rank_bound _ c d h
    rw [common_rank3,copies3_size] at ht
    exact Nat.le_sub_of_add_le ht

theorem same_totals (K : Type*) [Field K] (c d t : ℕ) :
    (∀ u v, exactJet (copies3 K true n) u v → c*u+d*v ≤ t) ↔
    (∀ u v, exactJet (copies3 K false n) u v → c*u+d*v ≤ t) := by
  constructor <;> intro h u v hv
  · obtain ⟨x,y,hx,hy⟩ := (all_weights true n K c d).1
    exact ((all_weights false n K c d).2 ⟨u,v,hv,rfl⟩).trans (hy ▸ h x y hx)
  · obtain ⟨x,y,hx,hy⟩ := (all_weights false n K c d).1
    exact ((all_weights true n K c d).2 ⟨u,v,hv,rfl⟩).trans (hy ▸ h x y hx)

end
end Sections
