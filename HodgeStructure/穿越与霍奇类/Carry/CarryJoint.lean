import CarryExact
namespace Sections
open LinearMap Module Submodule
noncomputable section
variable {K V W H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K H]
variable {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
variable {V' W' H' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] [AddCommGroup H'] [Module K H']
    [FiniteDimensional K V'] [FiniteDimensional K W'] [FiniteDimensional K H']

variable (a : Data K B V W H) (b : Data K (Dual K B) V' W' H')

def LiftPair (q : ℕ) :=
    ∃ f : Fin q → B, ∃ g : Fin q → Dual K B, ∃ x : Fin q → V, ∃ y : Fin q → V',
    (∀ i, a.test (x i) = 0 ∧ a.reduce (x i)=a.slots (f i)) ∧
    (∀ j, b.test (y j) = 0 ∧ b.reduce (y j)=b.slots (g j)) ∧
    ∀ i j, g j (f i) = if i=j then 1 else 0

omit [FiniteDimensional K B] [FiniteDimensional K V] [FiniteDimensional K W]
  [FiniteDimensional K H] [FiniteDimensional K V'] [FiniteDimensional K W']
  [FiniteDimensional K H'] in
theorem joint_iff (q : ℕ) : LiftPair a b q ↔ Fits (good a) (good b) q := by
  constructor
  · rintro ⟨f,g,x,y,hx,hy,h⟩
    exact ⟨f,g,fun i => (good_iff a _).mpr ⟨x i,hx i⟩,
      fun j => (good_iff b _).mpr ⟨y j,hy j⟩,h⟩
  · rintro ⟨f,g,hf,hg,h⟩
    choose x hx using fun i => (good_iff a _).mp (hf i)
    choose y hy using fun j => (good_iff b _).mp (hg j)
    exact ⟨f,g,x,y,hx,hy,h⟩

theorem joint :
    ∃ q, IsGreatest {r | LiftPair a b r} q ∧
    q=finrank K (pairImage (good a) (good b)) ∧
    finrank K B ≤ q + loss a + loss b := by
  exact ⟨_, by simp only [joint_iff]; exact exact_count _ _,rfl,common a b⟩

end
end Sections
