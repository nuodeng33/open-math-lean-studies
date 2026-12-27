module

public import LogRank.VectorPrice

/-! The cross correlation splits into the scalar test and two
smaller Euclidean tests. The residuals need no bound on dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset
variable {I X Y : Type} [Fintype I] [DecidableEq I] {Z : X → Y → ℝ}

def main (a : I → ℝ) (e : I → Bool) := probe univ a e/norm I
def kept (a : I → ℝ) (e : I → Bool) := clip (probe univ a e)/norm I
def rest (a : I → ℝ) (e : I → Bool) := 4*(probe univ a e - clip (probe univ a e))/norm I

theorem decompose (a b : I → ℝ) :
    (Fintype.card (I → Bool):ℝ)*(4*∑ i, a i*b i) =
      4*(∑ e, clip (probe univ a e)*clip (probe univ b e)) +
      (Fintype.card (I → Bool):ℝ)*((∑ e, rest a e*main b e) +
        ∑ e, kept a e*rest b e) := by
  rw [mul_left_comm _ (4:ℝ),← cross,← sum_add_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have hp := norm_pos I
  have hq : (Fintype.card (I → Bool):ℝ) = (norm I)^2 :=
    (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  unfold rest main kept
  rw [hq]
  field_simp
  ring

theorem Feasible.split (h : Feasible Z) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (a : J → X → ℝ) (b : J → Y → ℝ) (U V : X → Y → ℝ),
      (∀ j x, |a j x| ≤ 8) ∧ (∀ j y, |b j y| ≤ 8) ∧ Feasible U ∧ Feasible V ∧
      ∀ x y, (Fintype.card J:ℝ)*(4*Z x y) =
        4*(∑ j, a j x*b j y) + (Fintype.card J:ℝ)*(U x y+V x y) := by
  classical
  obtain ⟨I,_,a,b,ha,hb,rfl⟩ := h
  let U := gramPair (fun x => rest (a x)) (fun y => main (b y))
  let V := gramPair (fun x => kept (a x)) (fun y => rest (b y))
  refine ⟨I → Bool,inferInstance,inferInstance,
    fun e x => clip (probe univ (a x) e),fun e y => clip (probe univ (b y) e),
    U,V,fun _ _ => (clip_bounds _).1,fun _ _ => (clip_bounds _).1,?_,?_,?_⟩
  · exact ⟨I → Bool,inferInstance,_,_,fun x => tail_ball (ha x),fun y => main_ball (hb y),rfl⟩
  · exact ⟨I → Bool,inferInstance,_,_,fun x => clip_ball (ha x),fun y => tail_ball (hb y),rfl⟩
  exact fun x y => decompose (a x) (b y)

end LogRank.SignTest
