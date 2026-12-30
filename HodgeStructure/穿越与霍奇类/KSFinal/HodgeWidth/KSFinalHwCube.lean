import KSFinalHwPeriod
import Mathlib.Data.Fintype.Pi

namespace KSFinal
namespace HodgeWidth

variable {ι α : Type*}

def cube (ι : Type*) := {x : Vec ι | ∀ i, x i = 1 ∨ x i = -1}

theorem cube_signs : Signs (cube ι) := fun _ h i => h i

theorem cube_pair : Paired (cube ι) := by
  intro s hs i
  rw [Pi.neg_apply]
  have := hs i
  omega

theorem cube_all (n : ℕ) (x : Vec ι) (h : Fits n x) : Word (cube ι) n x := by
  induction n generalizing x with
  | zero =>
    have e : x = 0 := by
      funext i
      have := h i
      simp only [Pi.zero_apply]; omega
    rw [e]; exact Word.nil
  | succ n ih =>
    let v : Vec ι := fun i => if 0 < x i then 1 else -1
    have g : v ∈ cube ι := by intro i; unfold v; split <;> simp
    have f : Fits n (x-v) := by
      intro i
      rw [Pi.sub_apply]
      have := h i
      unfold v; split <;> omega
    have y := Word.step g (ih _ f)
    rwa [add_sub_cancel] at y

theorem cube_equal : P (cube ι) = Q (cube ι) :=
  of_exact cube_signs cube_pair (fun n x _ => cube_all n x)

theorem cube_finite [Finite ι] : (cube ι).Finite := by
  let f : (ι → Bool) → Vec ι := fun b i => if b i then 1 else -1
  refine (Set.finite_range f).subset ?_
  intro x hx
  refine ⟨fun i => decide (x i = 1),?_⟩
  funext i
  rcases hx i with h|h <;> norm_num [f,h]

theorem cube_path [Finite ι] (c : Chamber (cube ι) α) (n : ℕ) (x : Vec ι)
    (d : c.dominant x) (f : Fits n x) : c.Path n x :=
  (c.word_iff cube_signs cube_finite n x d).mp (cube_all n x f)

end HodgeWidth
end KSFinal
