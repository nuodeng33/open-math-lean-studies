module

public import LogRank.SquareSlotControl

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d N : ℕ} {v f : Key Z d → ℝ}
    {X ε : ℝ}

theorem scalar_square (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

theorem dot_stage (f v z : Key Z d → ℝ) (m : ℕ) :
    f ⬝ᵥ stage v m *ᵥ z = (stage v m *ᵥ f) ⬝ᵥ z := by
  rw [adjoint,(stage_shrink _ _).symmetric]

theorem dot_control (x y : Key Z d → ℝ) {a b : ℝ} (h : en x ≤ a) (g : en y ≤ b) :
    (x ⬝ᵥ y)^2 ≤ a*b :=
  (Angle.cs x y).trans (mul_le_mul h g (en_nn _) ((en_nn _).trans h))

theorem dot_step (hx : controlled v f N X) (hd : 1 ≤ d)
    (m : ℕ) (hm : m < N) (mpt : Key Z d → ℝ)
    (he : mpt = hankel v *ᵥ Jet.one Z d) :
    (f ⬝ᵥ (stage v (m+1) *ᵥ mpt - stage v m *ᵥ mpt))^2 ≤ wt (m+1)*X*reg m := by
  obtain ⟨P,hP,hb⟩ := stage_transition v m
  rw [← hb,← mulVec_mulVec,← mulVec_sub,dot_stage]
  apply dot_control _ _ (stage_first hx hd (m+1) hm)
  have hg := hP.res (Jet.one Z d)
  rwa [one_en,mul_one,← he] at hg

theorem dot_tail (hx : controlled v f N X) (hd : 1 ≤ d) (hf : en f ≤ 1)
    (hX : 0 ≤ X) (he : 0 < ε) (hN : 1 ≤ wt N * ε)
    (q : Key Z d → ℝ) (hq : q = hankel v *ᵥ Jet.one Z d) :
    (f ⬝ᵥ (q-stage v 0 *ᵥ q))^2 ≤ 16*(ε+X) := by
  let b := 4*(ε+X)
  let w := fun m => reg m * wt m
  let R := fun m => f ⬝ᵥ (q - stage v m *ᵥ q)
  have hf' : en (q - stage v N *ᵥ q) ≤ reg N := by
    have hg := (step_of_shrink (stage_shrink v N)).res (Jet.one Z d)
    rwa [one_en,mul_one,← hq] at hg
  have hend : R N ^ 2 ≤ b*w N := by
    have hb : 1 ≤ 4*(ε+X)*wt N := by nlinarith [mul_nonneg hX (wt_pos N).le]
    refine (dot_control _ _ hf hf').trans ?_
    rw [one_mul]
    exact (le_mul_of_one_le_right (reg_pos _).le hb).trans_eq (by unfold b w; ring)
  have hs (m : ℕ) (hm : m < N) :
      R m ^ 2 ≤ 2*(R (m+1) ^ 2+b*w m) := by
    let z := f ⬝ᵥ (stage v (m+1) *ᵥ q - stage v m *ᵥ q)
    have hdif : R m = R (m+1) + z := by unfold R z; rw [← dotProduct_add,sub_add_sub_cancel]
    rw [hdif]
    apply (scalar_square _ _).trans
    have hdiff : z^2 ≤ b*w m := by
      apply (dot_step hx hd m hm q hq).trans
      rw [wt_succ]
      have h' := mul_nonneg (mul_nonneg he.le (wt_pos m).le) (reg_pos m).le
      unfold b w
      nlinarith only [h']
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiff) (by norm_num)
  have hh := geometric_tail w (fun j => R j ^ 2)
    (by unfold b; positivity : 0 ≤ b)
    (fun m => mul_pos (reg_pos _) (wt_pos _)) fast_decay hend hs 0 (Nat.zero_le _)
  refine hh.trans_eq ?_
  norm_num [b,w,reg,amp,wt]
  ring

theorem dot_bound (hx : controlled v f N X) (hd : 1 ≤ d) (hf : en f ≤ 1)
    (hv : en v ≤ 1) (hz : f (empty Z d) = 0)
    (hX : 0 ≤ X) (he : 0 < ε) (hN : 1 ≤ wt N * ε) :
    (f ⬝ᵥ v)^2 ≤ 34*(ε+X) := by
  let q := hankel v *ᵥ Jet.one Z d
  have hq : en q ≤ 1 := (hankel_norm _).trans hv
  have h0 : (f ⬝ᵥ (stage v 0 *ᵥ q))^2 ≤ X := by
    rw [dot_stage]
    exact (dot_control _ _ (stage_first hx hd 0 (Nat.zero_le _)) hq).trans_eq
      (by simp [wt])
  have hr := dot_tail hx hd hf hX he hN q rfl
  have ha : f ⬝ᵥ v = f ⬝ᵥ (q-stage v 0 *ᵥ q) + f ⬝ᵥ (stage v 0 *ᵥ q) := by
    rw [← dotProduct_add,sub_add_cancel]
    exact (hankel_singleton f v hz).symm
  rw [ha]
  apply (scalar_square _ _).trans
  linarith

end LogRank.Square
