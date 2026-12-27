module

public import RA18.SparseShearMove
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! An explicit linear and quadratic change of moment coordinates for one shear. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Shear
open Matrix Finset Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A B : Matrix ι (Fin r) ℝ} {w v b : ι → ℝ} {h x : Fin r → ℝ} {S : Finset ι}

/-- Column j expands the change in the outer product of row j in the original basis. -/
structure Coordinates (A : Matrix ι (Fin r) ℝ) (b : ι → ℝ) (h : Fin r → ℝ) where
  L : Matrix ι ι ℝ
  Q : Matrix ι ι ℝ
  R : ι → ℝ
  first : ∀ i x, (∑ j, L j i * ((A *ᵥ x) j)^2) =
    2 * (A *ᵥ x) i * (b i * (h ⬝ᵥ x))
  second : ∀ i x, (∑ j, Q j i * ((A *ᵥ x) j)^2) = (b i * (h ⬝ᵥ x))^2

  dir : ∀ x, (∑ j, R j * ((A *ᵥ x) j)^2) = (h ⬝ᵥ x)^2

theorem expansion (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (y : Fin r → ℝ) :
    ∃ p : ι → ℝ, ∀ x, (∑ j, p j * ((A *ᵥ x) j)^2) = (y ⬝ᵥ x)^2 := by
  have hs := hi.span_eq_top_of_card_eq_finrank' (by
    rwa [Module.finrank_pi,Sym2.card,Fintype.card_fin,Nat.choose_two_right,
      Nat.add_sub_cancel,mul_comm (r+1)])
  let H : Matrix Unit (Fin r) ℝ := Matrix.of fun _ => y
  have hh : moment H () ∈ Submodule.span ℝ (Set.range (moment A)) := by simp [hs]
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hh
  refine ⟨v,fun x => ?_⟩
  rw [moment_value,hv]
  have hz := moment_value H univ (fun _ => 1) x
  simpa [H,mulVec] using hz.symm

theorem coordinates (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (b : ι → ℝ) (h : Fin r → ℝ) :
    Nonempty (Coordinates A b h) := by
  choose p hp using expansion hi hn
  let q := fun i => p (b i • h)
  let l := fun i j => p (A i + b i • h) j - p (A i) j - q i j
  refine ⟨⟨Matrix.of fun j i => l i j,Matrix.of fun j i => q i j,p h,?_,?_,hp h⟩⟩
  · intro i x
    simp only [of_apply,l,q,sub_mul,sum_sub_distrib,hp,add_dotProduct,
      smul_dotProduct,smul_eq_mul]
    change ((A *ᵥ x) i + b i * (h ⬝ᵥ x)) ^ 2 - ((A *ᵥ x) i)^2 -
      (b i * (h ⬝ᵥ x)) ^ 2 = _
    ring
  intro i x
  simp only [of_apply,q,hp,smul_dotProduct,smul_eq_mul]

namespace Coordinates
variable (C : Coordinates A b h)

def mix (t : ℝ) : Matrix ι ι ℝ := 1 + t • C.L + t^2 • C.Q

theorem eval (t : ℝ) (v : ι → ℝ) (x : Fin r → ℝ) :
    cost (move A b h t) v x = cost A (C.mix t *ᵥ v) x := by
  have he (M : Matrix ι ι ℝ) :
      (∑ i, (M *ᵥ v) i * ((A *ᵥ x) i)^2) =
      ∑ j, v j * ∑ i, M i j * ((A *ᵥ x) i)^2 := by
    simp only [mulVec,dotProduct,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  simp only [mix,add_mulVec,one_mulVec,smul_mulVec,cost,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_mul,mul_assoc,sum_add_distrib]
  rw [← mul_sum,← mul_sum,he,he]
  simp only [C.first,C.second,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [move_apply]
  ring

end Coordinates

end RA18.Weight.Shear
