import LoomPrice
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]
variable (e : Bool) (n : ℕ)

theorem threshold (K : Type*) [Field K] {i : ℕ} (hi : i < n) :
    IsGreatest {v | ∃ u, 3*n+3*i+1 ≤ u ∧ exactJet (copies3 K e n) u v}
      (6*n-3*i-(if e then 2 else 3)) := by
  have ht : debt e (3*i+1) = if e then 1 else 2 := by
    cases e <;> simp [debt, Nat.mul_add, ←mul_assoc, Nat.add_mod]
    omega
  have h1 : 3*i+1+debt e (3*i+1) ≤ 3*n := by
    rw [ht]; split <;> omega
  constructor
  · refine ⟨_,le_rfl,?_⟩
    have he := (interior (K:=K) e n (3*i+1)).mpr h1
    rw [←add_assoc,ht] at he
    convert he using 1
    split <;> omega
  · rintro v ⟨u,hu,hv⟩
    rw [measured,allowed] at hv
    have := debt_le e (show 3*i+1 ≤ u-3*n by omega)
    rw [ht] at this
    split_ifs at this ⊢ <;> omega

theorem gap12 (K : Type*) [Field K] :
    exactJet (copies3 K true 12) 37 70 ∧
    (∀ u v, 37 ≤ u → exactJet (copies3 K false 12) u v → v ≤ 69) ∧
    exactJet (copies3 K false 12) 37 69 ∧
    ∀ c d, rectangular (copies3 K true 12) c d=rectangular (copies3 K false 12) c d := by
  exact ⟨(measured _ _ _ _).mpr (by unfold allowed; decide),fun u v h hv =>
    (threshold false 12 K (i:=0) (by decide)).2 ⟨u,h,hv⟩,
    (measured _ _ _ _).mpr (by unfold allowed; decide),fun c d => by rw [common_rank3,common_rank3]⟩

end
end Sections
