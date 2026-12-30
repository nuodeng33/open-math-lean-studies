import LoomFinal
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]

theorem omitted (K : Type*) [Field K] {n i : ℕ} (hi : i<n) :
    let u:=3*n+3*i+1
    let v:=6*n-3*i-2
    exactJet (copies3 K true n) u v ∧
    (∀ x y, u ≤ x → v ≤ y → exactJet (copies3 K true n) x y → x=u ∧ y=v) ∧
    (∀ x y, u ≤ x → v ≤ y → ¬exactJet (copies3 K false n) x y) := by
  intro u v
  have hc := (threshold true n K hi).2
  have hf := (threshold false n K hi).2
  constructor
  · rw [measured,allowed]
    have h1 : u - 3*n=3*i+1 := by unfold u;omega
    rw [h1,debt]
    simp [Nat.add_mod]
    unfold v
    omega
  constructor
  · intro x y hx hy h
    have hm : y ≤ v := hc ⟨x,hx,h⟩
    rw [measured,allowed,debt] at h
    unfold u at hx ⊢
    unfold v at hy hm ⊢
    simp only [ite_true] at h
    split at h <;> omega
  · intro x y hx hy h
    have hm : y ≤ 6*n-3*i-3 := hf ⟨x,hx,h⟩
    unfold v at hy
    omega

end
end Sections
