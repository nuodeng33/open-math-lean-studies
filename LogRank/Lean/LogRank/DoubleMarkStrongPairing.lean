module

public import LogRank.DoubleMarkStrongPeak

/-! Control the required first order with growth 12 per stage. Its
regularized increments are still geometrically summable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark.Strong

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}
variable {ε : ℝ}

theorem dot_step (hx : ∀ m ≤ N, en (stage v m *ᵥ f) ≤ (12:ℝ)^m * X)
    (m : ℕ) (hm : m < N) (mpt : Key Z d → ℝ)
    (he : mpt = hankel v *ᵥ Jet.one Z d) :
    (f ⬝ᵥ (stage v (m+1) *ᵥ mpt - stage v m *ᵥ mpt))^2 ≤ 12^(m+1)*X*reg m := by
  obtain ⟨P,hP,hb⟩ := stage_transition v m
  rw [← hb,← mulVec_mulVec,← mulVec_sub,dot_stage]
  apply dot_control _ _ (hx (m+1) hm)
  have hg := hP.res (Jet.one Z d)
  rwa [one_en,mul_one,← he] at hg

theorem dot_tail (hx : ∀ m ≤ N, en (stage v m *ᵥ f) ≤ (12:ℝ)^m * X) (hf : en f ≤ 1)
    (hX : 0 ≤ X) (he : 0 < ε) (hN : 1 ≤ 12^N * ε)
    (q : Key Z d → ℝ) (hq : q = hankel v *ᵥ Jet.one Z d) :
    (f ⬝ᵥ (q-stage v 0 *ᵥ q))^2 ≤ 48*(ε+X) := by
  let b := 12*(ε+X)
  let w := fun m => reg m * (12:ℝ)^m
  let R := fun m => f ⬝ᵥ (q - stage v m *ᵥ q)
  have hf' : en (q - stage v N *ᵥ q) ≤ reg N := by
    have hg := (step_of_shrink (stage_shrink v N)).res (Jet.one Z d)
    rwa [one_en,mul_one,← hq] at hg
  have hend : R N ^ 2 ≤ b*w N := by
    have hb : 1 ≤ 12*(ε+X)*12^N := by nlinarith [mul_nonneg hX (by positivity : (0:ℝ) ≤ 12^N)]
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
      apply (dot_step hx m hm q hq).trans
      rw [pow_succ']
      have h' := mul_nonneg (mul_nonneg he.le (by positivity : (0:ℝ) ≤ 12^m)) (reg_pos m).le
      unfold b w
      nlinarith only [h']
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiff) (by norm_num)
  have hr (m : ℕ) : 4*w (m+1) ≤ w m := by
    unfold w
    rw [pow_succ',← reg_succ m]
    nlinarith only [mul_pos (reg_pos (m+1)) (by positivity : (0:ℝ) < 12^m)]
  have hh := geometric_tail w (fun j => R j ^ 2)
    (by unfold b; positivity : 0 ≤ b)
    (fun m => mul_pos (reg_pos _) (by positivity)) hr hend hs 0 (Nat.zero_le _)
  refine hh.trans_eq ?_
  norm_num [b,w,reg,amp,wt]
  ring

theorem dot_bound (hx : ∀ m ≤ N, en (stage v m *ᵥ f) ≤ (12:ℝ)^m * X) (hf : en f ≤ 1)
    (hv : en v ≤ 1) (hz : f (empty Z d) = 0)
    (hX : 0 ≤ X) (he : 0 < ε) (hN : 1 ≤ 12^N * ε) :
    (f ⬝ᵥ v)^2 ≤ 98*(ε+X) := by
  let q := hankel v *ᵥ Jet.one Z d
  have hq : en q ≤ 1 := (hankel_norm _).trans hv
  have h0 : (f ⬝ᵥ (stage v 0 *ᵥ q))^2 ≤ X := by
    rw [dot_stage]
    exact (dot_control _ _ (hx 0 (Nat.zero_le _)) hq).trans_eq
      (by simp)
  have hr := dot_tail hx hf hX he hN q rfl
  have ha : f ⬝ᵥ v = f ⬝ᵥ (q-stage v 0 *ᵥ q) + f ⬝ᵥ (stage v 0 *ᵥ q) := by
    rw [← dotProduct_add,sub_add_cancel]
    exact (hankel_singleton f v hz).symm
  rw [ha]
  apply (scalar_square _ _).trans
  linarith

end LogRank.Square.Fast.DoubleMark.Strong
