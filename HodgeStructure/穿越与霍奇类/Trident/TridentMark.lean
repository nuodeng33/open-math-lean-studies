import TridentMukai

namespace Cross

def iso (s d : ℤ) (j : Bool) : Col ≃ Col where
  toFun x := act s d (orient j x)
  invFun x := orient j (back s d x)
  left_inv x := by simp only [back_act, invol_orient]
  right_inv x := by simp only [invol_orient, act_back]

theorem iso_pair (s d : ℤ) (j : Bool) (x y : Col) :
    mukai (iso s d j x) (iso s d j y) = mukai x y := by
  exact (mukai_act _ _ (orient j x) (orient j y)).trans (sign_isom _ _ _)

theorem iso_input (s d a b : ℤ) (j : Bool) :
    iso s d j ⟨0,0,a,b⟩ = ⟨-(a*s^2*d+b),a,s*a,-s*a*d⟩ := by
  cases j <;> simp [iso,orient,act] <;> constructor <;> ring

theorem iso_primitive (s d : ℤ) (j : Bool) :
    iso s d j ⟨0,0,1,-s^2*d⟩ = ⟨0,1,s,-s*d⟩ := by
  rw [iso_input]
  simp

theorem point_rank (s d : ℤ) (j : Bool) :
    (iso s d j ⟨0,1,0,0⟩).r = if j then s else -s := by
  cases j <;> simp [iso,orient,act]

end Cross
