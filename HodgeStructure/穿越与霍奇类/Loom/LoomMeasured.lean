import LoomReach
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]
variable (e : Bool) (n : ℕ)

theorem measured (u v : ℕ) : exactJet (copies3 K e n) u v ↔
    allowed e n (u-3*n) (v-3*n) := by
  rw [observe]
  constructor
  · rintro ⟨T,S,h,hu,hv⟩
    have ha := copy_bound e n (show hit (copies3 K e n) (finrank K T) (finrank K S) from
      ⟨T,S,h,rfl,rfl⟩)
    rw [copies3_size] at hu hv
    have ht := debt_le e (show u-3*n ≤ finrank K T by omega)
    unfold allowed at *
    omega
  · intro h
    obtain ⟨i,j,⟨T,S,hT,rfl,rfl⟩,hu,hv⟩ := lower_bound e n K h
    exact ⟨T,S,hT,by rw [copies3_size];omega,by rw [copies3_size];omega⟩

theorem interior (r : ℕ) : exactJet (copies3 K e n) (3*n+r)
    (6*n-r-debt e r) ↔ r+debt e r ≤ 3*n := by
  rw [measured,allowed,Nat.add_sub_cancel_left]
  omega

theorem full_cap {u v : ℕ} (h : exactJet (copies3 K e n) u v) :
    u ≤ 6*n ∧ v ≤ 6*n ∧ u+v ≤ 9*n := by
  rw [measured,allowed] at h
  omega

end
end Sections
