import KSFinalThirtyTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace KSFinal.Four

abbrev M := Matrix (Fin 4) (Fin 4) ℚ

def C : M := !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-1,0]
def X : M := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
def Y : M := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
def Z : M := !![0,0,0,1; 0,0,-1,0; 0,-1,0,0; 1,0,0,0]
def H : M := !![0,1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1]

def A : M := !![0,1,0,0; -1,0,0,0; 0,0,0,-1; 0,0,1,0]
def B : M := !![0,0,0,1; 0,0,-1,0; 0,1,0,0; -1,0,0,0]
def D : M := !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]

theorem valid : C.transpose = -C ∧ C*C = -1 ∧
    X*X=1 ∧ Y*Y=1 ∧ Z*Z=1 ∧ X*Y = -(Y*X) ∧ X*Z = -(Z*X) ∧
    C*X=A ∧ C*Y=B ∧ C*Z=D ∧ A.transpose = -A ∧ B.transpose = -B ∧ D.transpose = -D := by
  decide +kernel

theorem symmetry : H.transpose*H=1 ∧ H*H.transpose=1 ∧ H.transpose*C*H=C ∧
    H*X*H.transpose=X ∧ H*Y*H.transpose=Z := by
  decide +kernel

/-- Components of half the wedge square of a two-form. -/
def cup (P : M) (a b c d : Fin 4) :=
  P a b * P c d - P a c * P b d + P a d * P b c

def omega (P : M) (a b c d : Fin 4) := cup A a b c d + cup P a b c d

theorem same_tensor : ∀ a b c d : Fin 4, omega B a b c d = omega D a b c d := by
  decide +kernel

theorem distinct (a b : ℚ) : Z ≠ a • X + b • Y := by
  intro h
  have h0 := congrArg (fun w : M => w 0 3) h
  norm_num [X,Y,Z] at h0

/-- The measured pair (the same skew form and the same four-form) cannot
    determine the plane of Clifford axes on a four-dimensional space. -/
theorem no_recovery :
    ¬ ∃ F : M → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℚ) → Set M,
      F C (omega B) = {m | ∃ a b : ℚ, m = a • X + b • Y} ∧
      F C (omega D) = {m | ∃ a b : ℚ, m = a • X + b • Z} := by
  rintro ⟨F,h,h'⟩
  have he : omega B = omega D :=
    funext fun a => funext fun b => funext fun c => funext (same_tensor a b c)
  have hz : Z ∈ F C (omega D) := by
    rw [h']
    exact ⟨0,1,by simp⟩
  rw [← he,h] at hz
  obtain ⟨a,b,hab⟩ := hz
  exact distinct a b hab

end KSFinal.Four
