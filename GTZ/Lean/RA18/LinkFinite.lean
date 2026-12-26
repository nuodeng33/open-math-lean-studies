module

public import RA18.LinkSeparation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! The unit directions that do not give a strict completion form a
finite set. The proof uses separation by one of finitely many signs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Link

variable {b c : Fin r → ℝ}

def misses (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) :=
  {b : Fin r → ℝ | sq b = 1 ∧ ¬ Completes A w b}

theorem minus_tangent (hb : sq b = 1) (hc : sq c = 1) (hn : b ≠ c) :
    0 < b ⬝ᵥ (b-c) := by
  have hq := (sq_nonnegative (b-c)).lt_of_ne
    (Ne.symm (mt (sq_zero_iff _).mp (sub_ne_zero.mpr hn)))
  rw [sq_dot] at hb hc
  rw [sq_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm c b,hb,hc] at hq
  rw [dotProduct_sub,hb]
  linarith

abbrev Prefix (ι : Type) [Fintype ι] (r : ℕ) := {T : Finset ι // T.card + 1 = r}

theorem negative_tests (hm : Minimum A w) :
    ∃ y : Prefix ι r → Fin r → ℝ, ∀ T, gap A w T.val (y T) < 0 := by
  have h (T : Prefix ι r) : ∃ x, gap A w T.val x < 0 := by
    obtain ⟨x,hx,he⟩ := small_cut A (show T.val.card < r by have := T.property;omega)
    refine ⟨x,?_⟩
    rw [gap,sum_eq_zero (fun j hj => by rw [he _ hj];norm_num),zero_sub]
    exact neg_neg_of_pos (cost_pos hm.full hm.pos hx)
  exact Classical.axiomOfChoice h

def orient (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (y : Prefix ι r → Fin r → ℝ) (b : Fin r → ℝ) (T : Prefix ι r) : Option Bool :=
  if ∀ z, 0 ≤ gap A w T.val z + (b ⬝ᵥ z)^2 then some (decide (0 < b ⬝ᵥ y T)) else none

theorem sign_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : decide (0 < x) = decide (0 < y)) : 0 < x * y := by
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · exact mul_pos_of_neg_of_neg h k
  · simp [h.not_gt,k] at he
  · simp [k.not_gt,h] at he
  · exact mul_pos h k

theorem orient_inj (hm : Minimum A w) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1)
    {y : Prefix ι r → Fin r → ℝ} (hy : ∀ T, gap A w T.val (y T) < 0) :
    Set.InjOn (orient A w y) (misses A w) := by
  rintro b ⟨hb,hbo⟩ c ⟨hc,_⟩ he
  by_contra hne
  obtain ⟨S,hs⟩ := tangent hm hi hn hu hb hbo (b-c)
    (sub_ne_zero.mpr hne) (minus_tangent hb hc hne).le
  let T : Prefix ι r := ⟨S,hs.card⟩
  have he' := congrFun he T
  have hp : ∀ z, 0 ≤ gap A w T.val z + (b ⬝ᵥ z)^2 := hs.psd
  rw [orient,orient,ite_eq_left hp] at he'
  split at he'
  · rename_i hq
    have h₁ : b ⬝ᵥ y T ≠ 0 := by
      intro h
      have hv := hp (y T)
      rw [h] at hv
      linarith only [hv,hy T]
    have h₂ : c ⬝ᵥ y T ≠ 0 := by
      intro h
      have hv := hq (y T)
      rw [h] at hv
      linarith only [hv,hy T]
    obtain ⟨x,hx,hz⟩ := hs.kernel
    have hd := hs.sign x hx hz
    have hh := same_cap hp hq hz (left_ne_zero_of_mul hd.ne') (hy T)
      (sign_eq h₁ h₂ (Option.some.inj he'))
    rw [sub_dotProduct] at hd
    linarith only [hd,hh]
  contradiction

theorem finite_misses (hm : Minimum A w) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1) :
    (misses A w).Finite := by
  obtain ⟨y,hy⟩ := negative_tests hm
  exact Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) (orient_inj hm hi hn hu hy)
    (Set.finite_univ)

end Link
end RA18.Weight
