module

public import RA18.SparseIndexStart
import Mathlib.Tactic.Ring

/-! A hypothetical failed positive-index bound gives a chart in which
both top singular vectors have nonnegative coordinates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

structure Normal (Q : Chart ι r) (g : ℝ) (u : Fin r → ℝ) (v : Q.J → ℝ) : Prop
    extends Mode Q.T g u v where
  posL : ∀ i, 0 ≤ u i
  posR : ∀ j, 0 ≤ v j

theorem normal_exists (Q : Chart ι r) (hn : ¬ Two (fun x => sq (Q.Tᵀ *ᵥ x) - sq x)) :
    ∃ (P : Chart ι r), ∃ g u v, Normal P g u v := by
  obtain ⟨g,u,v,h⟩ := mode_of_not_two Q.grows hn
  let a := orient u
  let b := orient v
  let f := fun i => if hi : i ∈ Q.I then a (Q.lead.symm ⟨i,hi⟩)
    else b ⟨i,mem_compl.mpr hi⟩
  have hf (i) : (f i)^2 = 1 := by
    unfold f
    split
    · exact orient_sq u _
    exact orient_sq v _
  have h₁ (i) : f (Q.lead i) = a i := by
    simp [f,(Q.lead i).property]
  have h₂ (j : Q.J) : f j.val = b j := by
    simp [f,mem_compl.mp j.property]
  let B := signs f a Q.A
  have hb : Wins B Q.w Q.I := by
    intro x
    apply sub_nonneg.mp
    change 0 ≤ gap (signs f a Q.A) Q.w Q.I x
    rw [sign_gap hf]
    exact sub_nonneg.mpr (Q.tight _)
  have hs (x : Fin r → ℝ) (i) :
      Real.sqrt (Q.w (Q.lead i)) * (B *ᵥ x) (Q.lead i) = x i := by
    unfold B
    rw [signs_apply,reflect,h₁,mul_left_comm,Q.scaled,reflect,← mul_assoc,← pow_two,
      show (a i)^2 = 1 from orient_sq u i,one_mul]
  let P : Chart ι r := ⟨B,Q.w,Q.I,Q.lead,signed_minimum hf (orient_sq u) Q.hm,Q.budget,hb,hs⟩
  have he : P.T = signs a b Q.T := by
    ext i j
    change Real.sqrt (1 - Q.e j) * (f j.val * Q.A j.val i * a i) =
      a i * (Real.sqrt (1 - Q.e j) * Q.A j.val i) * b j
    rw [h₂];ring
  refine ⟨P,g,reflect a u,reflect b v,?_,orient_nn u,orient_nn v⟩
  rw [he]
  exact h.signs (orient_sq u) (orient_sq v)

theorem normal_failure {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}
    (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hc : I.card = r) (hi : Wins A w I) (hn : ¬ Two (gap A w Iᶜ)) :
    ∃ (Q : Chart ι r), ∃ g u v, Normal Q g u v := by
  obtain ⟨Q,hQ⟩ := start_chart hm ht hc hi hn
  exact normal_exists Q hQ

end RA18.Weight.Index
