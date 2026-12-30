import KSFinalAjTest

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

/-- A central section lifts through the first jet if the linear
    coefficient vanishes. At second order we allow every finite
    first-order correction to the section. -/
def admitted (f : Row K V B) (k : Bool) (z : B) :=
  f.first z=0 ∧ (k=true → ∃ L, f.second z+adjustment f L=0)

def pairs (f : Row K V B) (g : Row K V (Dual K B)) (k : Bool) (n : ℕ) :=
  ∃ (v : Fin n→B) (w : Fin n→Dual K B),
    (∀ i,admitted f k (v i)) ∧ (∀ j,admitted g k (w j)) ∧
    ∀ i j,w j (v i)=if i=j then 1 else 0

/-- The observable uses the maximal number of biorthogonal slots
    that lift on both sides, at two orders of the same diagram. -/
def measured (K V B : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup B] [Module K B] (x y : ℕ) :=
  ∃ (f : Row K V B) (g : Row K V (Dual K B)) (s t : ℕ),
    compatible f g ∧ x+s=finrank K B ∧ y+t=finrank K B ∧
    IsGreatest {n | pairs f g false n} s ∧ IsGreatest {n | pairs f g true n} t

theorem admit_left (f : Row K V B) (x : B) : admitted f false x ↔ x∈stage1 f := by
  simp [admitted,stage1]

theorem admit_right (f : Row K V B) (x : B) : admitted f true x ↔ x∈stage2 f := by
  simp [admitted,lift_criterion]

variable (f : Row K V B) (g : Row K V (Dual K B))

theorem pair_left (n : ℕ) :
    pairs f g false n ↔ Fits (stage1 f) (stage1 g) n := by
  simp only [pairs,admit_left,Fits]

theorem pair_right (n : ℕ) :
    pairs f g true n ↔ Fits (stage2 f) (stage2 g) n := by
  simp only [pairs,admit_right,Fits]

end ArtinJets
end
end KSFinal
