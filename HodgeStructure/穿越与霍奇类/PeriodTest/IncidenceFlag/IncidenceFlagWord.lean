import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel

/-! Word coefficients before taking the alternating subcomplex. -/
namespace IncidenceFlag
variable {ι K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def wedgeD (A : ι → Module.End K V) (x : List ι → V) : List ι → V
  | [] => 0
  | i :: l => A i (x l) - wedgeD A (fun w => x (i :: w)) l

theorem natural (A : ι → Module.End K V) (B : ι → Module.End K W)
    (f : V →ₗ[K] W) (h : ∀ i v, f (A i v) = B i (f v)) (x : List ι → V) (l : List ι) :
    f (wedgeD A x l) = wedgeD B (fun w => f (x w)) l := by
  induction l generalizing x with
  | nil => simp [wedgeD]
  | cons i l ih => rw [wedgeD, wedgeD, map_sub, h, ih]

theorem diff_sub (A : ι → Module.End K V) (x y : List ι → V) (l : List ι) :
    wedgeD A (fun w => x w - y w) l = wedgeD A x l - wedgeD A y l := by
  induction l generalizing x y with
  | nil => simp [wedgeD]
  | cons i l ih =>
    rw [wedgeD, wedgeD, wedgeD, map_sub, ih (fun w => x (i :: w)) (fun w => y (i :: w))]
    abel

theorem diff_sq (A : ι → Module.End K V) (h : ∀ i j, Commute (A i) (A j))
    (x : List ι → V) (l : List ι) : wedgeD A (wedgeD A x) l = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [wedgeD, natural A A (A i) (fun j v => DFunLike.congr_fun (h i j).eq v) x l]
    change _ - wedgeD A (fun w => A i (x w) - wedgeD A (fun t => x (i :: t)) w) l = _
    rw [diff_sub A (fun w => A i (x w)) (wedgeD A (fun t => x (i :: t))), ih, sub_zero,
      sub_self]

end IncidenceFlag
