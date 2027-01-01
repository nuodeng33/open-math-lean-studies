import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic

namespace KSShear

def out (a b : ℤ) : Prop := 0 < (b-a)%12 ∧ (b-a)%12 ≤ 4

theorem asymm {a b : ℤ} (h : out a b) : ¬ out b a := by
  unfold out at *
  omega

/-- In sixteen consecutive indices, two usable orientations have consecutive centres. -/
theorem candidates (j f g t : ℤ) :
    ∃ i c : ℤ, 16*t < i ∧ i+2 ≤ 16*(t+1) ∧
      i+j = 2*c ∧ out f (i+j-g) ∧ out f (i+2+j-g) := by
  let i₀ := 16*t+1+(j-1)%2
  let z := (g+f-i₀-j)%12
  let i := i₀+2*(z/2+1)
  refine ⟨i,(i+j)/2,?_⟩
  unfold out
  dsimp [i,z,i₀]
  omega

theorem chooseBridge {G : Type} [AddCommGroup G] (x y : G) (nx : x ≠ 0)
    (j f g t : ℤ) :
    ∃ i c : ℤ, 16*t < i ∧ i ≤ 16*(t+1) ∧
      i+j = 2*c ∧ out f (i+j-g) ∧ y ≠ c • x := by
  obtain ⟨i,c,lo,hi,eq,z,z'⟩ := candidates j f g t
  by_cases e : y = c • x
  · refine ⟨i+2,c+1,by omega,hi,by omega,z',?_⟩
    intro p
    rw [e, add_zsmul, one_zsmul] at p
    exact nx (add_left_cancel (show c • x + x = c • x + 0 from by rw [add_zero]; exact p.symm))
  · exact ⟨i,c,lo,by omega,eq,z,e⟩

end KSShear