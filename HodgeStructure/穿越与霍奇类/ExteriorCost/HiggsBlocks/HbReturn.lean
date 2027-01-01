import HbChain

namespace HiggsBlocks
variable {W Y Z : Type}
variable [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup Z] [Module ℚ Z]
variable {N : Module.End ℚ W} {S : W →ₗ[ℚ] Z} {R : Z →ₗ[ℚ] W × W}
variable {K : Submodule ℚ Z} {hK : K ≤ LinearMap.ker (delta R)}

def Captures (T : Module.End ℚ Y) (E : W →ₗ[ℚ] Y) (N : Module.End ℚ W) : Prop :=
  Function.Injective E ∧
  (∀ x, ∃! v, T (x - E v) = x - E v) ∧
  (∀ v, ∃ x, T x - x = E v) ∧
  (∀ v, T (E v) = -(E v) - E (N v)) ∧
  (∀ x j, ((fall T)^j) x = 0 ↔ ∃ v, x = E v ∧ (N^j) v = 0)

theorem recover {k : ℕ} (h : Slots N S R) (b : K ≤ LinearMap.ker (delta R))
    (nil : ∀ v, (N^k) v = 0) :
    (∀ z, R (Twist S R z) = turn N (R z)) ∧
    (∀ z, boundary N (R (Twist S R z)) = boundary N (R z)) ∧
    (∀ v, boundary N (R (S v)) = 0) ∧
    (∀ z ∈ K, Twist S R z = z) ∧
    (∀ z, arrow S R K b (K.mkQ z) = K.mkQ (Twist S R z)) ∧
    Captures (arrow S R K b) (K.mkQ.comp S) N := by
  have e := link h b
  exact ⟨two_vals h,through h,pure h,keep b,descend b,
    faithful e nil,cover e nil,values e nil,linear e,kernels e nil⟩

end HiggsBlocks
