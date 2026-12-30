import PrismRank
namespace Sections
open Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W H : Type*} [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
variable (b : V →ₗ[K] W →ₗ[K] H)
variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem rank_bound (c d : ℕ) {u v : ℕ} (h : exactJet b u v) :
    c*u+d*v + rectangular b c d ≤ 2*(c*finrank K V+d*finrank K W) := by
  obtain ⟨T,S,ht,h1,h2⟩ := (observe b u v).mp h
  exact le_trans (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left c h1) (Nat.mul_le_mul_left d h2))
    (compare b c d ht)) (price c d T S).le

theorem rank_exact (c d : ℕ) :
    ∃ u v, exactJet b u v ∧
    c*u+d*v + rectangular b c d = 2*(c*finrank K V+d*finrank K W) := by
  obtain ⟨T,S,h,hR⟩ := chosen b c d
  exact ⟨_,_,realize_mute b h,by rw [←hR,price]⟩

theorem criterion (c d r : ℕ) :
    r ≤ rectangular b c d ↔
    ∀ u v, exactJet b u v → c*u+d*v+r ≤ 2*(c*finrank K V+d*finrank K W) := by
  constructor
  · intro hr u v h
    exact le_trans (Nat.add_le_add_left hr _) (rank_bound b c d h)
  · intro h
    obtain ⟨u,v,hv,he⟩ := rank_exact b c d
    have := h u v hv
    omega

end
end Sections
