import LoomCeil
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]
variable (e : Bool) (n : ℕ)

theorem lower_bound (K : Type*) [Field K] {t s : ℕ} (h : allowed e n t s) :
    ∃ i j, hit (copies3 K e n) i j ∧ t ≤ i ∧ s ≤ j := by
  induction n generalizing t s with
  | zero =>
    unfold allowed at h
    exact ⟨_,_,blankL (copies3 K e 0),by omega,by omega⟩
  | succ n ih =>
    change allowed e (n+1) t s at h
    unfold allowed at h
    by_cases ht : t=0
    · exact ⟨_,_,blankL (copies3 K e (n+1)),ht.le,by rw [copies3_size]; omega⟩
    by_cases hi : t ≥ 3
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
      subst t
      have he : debt e (3+j)=debt e j := by
        simp [debt, mul_add,Nat.add_mod]
      rw [he] at h
      obtain ⟨u,v,hr,h1,h2⟩ := ih (t:=j) (s:=s) (by unfold allowed; omega)
      refine ⟨_,_,(copy_step e n _ _).mpr ⟨_,_,_,_,blankR (mode K e),hr,rfl,rfl⟩,?_,?_⟩
      · rw [dim3]; omega
      · omega
    by_cases small : e=true ∧ t=1
    · obtain ⟨rfl,rfl⟩ := small
      refine ⟨_,_,(copy_step true n _ _).mpr
        ⟨1,1,_,_,one_each K,blankL (copies3 K true n),rfl,rfl⟩,le_rfl,?_⟩
      rw [copies3_size]
      have : debt true 1=1 := rfl
      omega
    · refine ⟨_,_,(copy_step e n _ _).mpr
        ⟨_,_,_,_,blankR (mode K e),blankL (copies3 K e n),rfl,rfl⟩,?_,?_⟩
      · rw [dim3];omega
      · rw [copies3_size]
        have hr : t=1 ∨ t=2 := by omega
        rcases hr with rfl|rfl <;> cases e <;> simp [debt] at h small <;> omega

end
end Sections
