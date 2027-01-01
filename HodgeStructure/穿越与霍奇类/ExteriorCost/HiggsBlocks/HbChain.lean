import HbSplit

namespace HiggsBlocks
variable {W Y Z : Type}
variable [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup Z] [Module ℚ Z]
variable {N : Module.End ℚ W} {E : W →ₗ[ℚ] Y} {D : Y →ₗ[ℚ] W}

def fall (A : Module.End ℚ Y) : Module.End ℚ Y := -A - 1

theorem chain (h : Link N E D) (v : W) (j : ℕ) :
    ((fall (braid E D))^j) (E v) = E ((N^j) v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ' N,mul_apply_eq_comp,mul_apply_eq_comp,ih]
    change -(braid E D _) - E _ = _
    rw [linear h]
    module

theorem fixed (A : Module.End ℚ Y) (x : Y) (h : A x = x) (j : ℕ)
    (z : ((fall A)^j) x = 0) : x = 0 := by
  induction j with
  | zero => simpa using z
  | succ j ih =>
    apply ih
    rw [pow_succ,mul_apply_eq_comp] at z
    change (fall A ^ j) (-A x - x) = 0 at z
    rw [h,map_sub,map_neg] at z
    simpa using show (fall A ^ j) x = (-1/2:ℚ) • (0:Y) from by
      rw [← z]
      module

theorem order (h : Link N E D) {k : ℕ} (nil : ∀ v, (N^k) v = 0)
    (v : W) (j : ℕ) :
    ((fall (braid E D))^j) (E v) = 0 ↔ (N^j) v = 0 := by
  rw [chain h]
  exact ⟨fun e => faithful h nil (e.trans E.map_zero.symm), fun e => by rw [e,map_zero]⟩

theorem kernels (h : Link N E D) {k : ℕ} (nil : ∀ v, (N^k) v = 0)
    (x : Y) (j : ℕ) :
    ((fall (braid E D))^j) x = 0 ↔ ∃ v, x = E v ∧ (N^j) v = 0 := by
  constructor
  · intro z
    obtain ⟨v,u,_⟩ := cover h nil x
    have eq : x = E v := by
      apply sub_eq_zero.mp
      apply fixed _ _ u (j+k)
      rw [map_sub]
      have right : (fall (braid E D) ^ (j+k)) (E v) = 0 := by
        rw [pow_add,mul_apply_eq_comp,chain h,nil,map_zero,map_zero]
      rw [right,sub_zero,add_comm j k,pow_add,mul_apply_eq_comp,z,map_zero]
    subst x
    exact ⟨v,rfl,(order h nil v j).mp z⟩
  · rintro ⟨v,rfl,z⟩
    exact (order h nil v j).mpr z

end HiggsBlocks
