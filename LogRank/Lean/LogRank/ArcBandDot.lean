module

public import LogRank.ArcBandFilter
public import LogRank.SquareSlotPairing

/-! Pull the weighted pairing back after telescoping sharp spectral projections. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Sobolev
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ}

variable {ε : ℝ}

theorem dot_step (hx : ∀ m ≤ N, en (G v N m *ᵥ f) ≤ (16:ℝ)^m * X)
    (m : ℕ) (hm : m < N) (mpt : Key Z d → ℝ)
    (he : mpt = kernel v *ᵥ Jet.one Z d) :
    (f ⬝ᵥ (G v N (m+1) *ᵥ mpt - G v N m *ᵥ mpt))^2 ≤ 16^(m+1)*X*reg m := by
  rw [← G_nested v N (Nat.le_succ m),← mulVec_mulVec,← mulVec_sub,adjoint,G_symm]
  apply dot_control _ _ (hx (m+1) hm)
  have hg := (G_step v N m).res (Jet.one Z d)
  rwa [one_en,mul_one,← he] at hg

theorem dot_tail (hx : ∀ m ≤ N, en (G v N m *ᵥ f) ≤ (16:ℝ)^m * X) (hf : en f ≤ 1)
    (hX : 0 ≤ X) (he : 0 < ε) (hN : 1 ≤ 16^N * ε)
    (q : Key Z d → ℝ) (hq : q = kernel v *ᵥ Jet.one Z d) :
    (f ⬝ᵥ (q-G v N 0 *ᵥ q))^2 ≤ 64*(ε+X) := by
  let b := 16*(ε+X)
  let w := fun m => reg m * (16:ℝ)^m
  let R := fun m => f ⬝ᵥ (q - G v N m *ᵥ q)
  have hf' : en (q - G v N N *ᵥ q) ≤ reg N := by
    have hg := (G_step v N N).res (Jet.one Z d)
    rwa [one_en,mul_one,← hq] at hg
  have hend : R N ^ 2 ≤ b*w N := by
    have hb : 1 ≤ 16*(ε+X)*16^N := by nlinarith [mul_nonneg hX (by positivity : (0:ℝ) ≤ 16^N)]
    refine (dot_control _ _ hf hf').trans ?_
    rw [one_mul]
    exact (le_mul_of_one_le_right (reg_pos _).le hb).trans_eq (by unfold b w; ring)
  have hs (m : ℕ) (hm : m < N) :
      R m ^ 2 ≤ 2*(R (m+1) ^ 2+b*w m) := by
    let z := f ⬝ᵥ (G v N (m+1) *ᵥ q - G v N m *ᵥ q)
    have hdif : R m = R (m+1) + z := by unfold R z; rw [← dotProduct_add,sub_add_sub_cancel]
    rw [hdif]
    apply (scalar_square _ _).trans
    have hdiff : z^2 ≤ b*w m := by
      apply (dot_step hx m hm q hq).trans
      rw [pow_succ']
      have h' := mul_nonneg (mul_nonneg he.le (by positivity : (0:ℝ) ≤ 16^m)) (reg_pos m).le
      unfold b w
      nlinarith only [h']
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiff) (by norm_num)
  have hr (m : ℕ) : 4*w (m+1) ≤ w m := by
    unfold w
    rw [pow_succ',← reg_succ m]
    nlinarith only [mul_pos (reg_pos (m+1)) (by positivity : (0:ℝ) < 16^m)]
  have hh := geometric_tail w (fun j => R j ^ 2)
    (by unfold b; positivity : 0 ≤ b)
    (fun m => mul_pos (reg_pos _) (by positivity)) hr hend hs 0 (Nat.zero_le _)
  refine hh.trans_eq ?_
  norm_num [b,w,reg,amp,wt]
  ring

theorem dot_bound_down (hx : ∀ m ≤ N, en (G v N m *ᵥ down Z d *ᵥ f) ≤ (16:ℝ)^m * X)
    (hf : en f ≤ 1) (hv : en v ≤ 1) (hz : f (empty Z d) = 0)
    (hX : 0 ≤ X) (he : 0 < ε) (hN : 1 ≤ 16^N * ε) :
    (f ⬝ᵥ v)^2 ≤ 130*((4:ℝ)^d)^2*(ε+X) := by
  let q := kernel v *ᵥ Jet.one Z d
  let y := down Z d *ᵥ f
  have hq : q = up Z d *ᵥ hankel v *ᵥ Jet.one Z d := by
    unfold q
    rw [kernel,
      ← mulVec_mulVec,up_one,← mulVec_mulVec]
  have hq' : en q ≤ ((4:ℝ)^d)^2 := by
    rw [hq]
    exact (up_cost _).trans (mul_le_of_le_one_right (sq_nonneg _) ((hankel_norm _).trans hv))
  have h0 : (y ⬝ᵥ (G v N 0 *ᵥ q))^2 ≤ X * ((4:ℝ)^d)^2 := by
    rw [adjoint,G_symm]
    exact (dot_control _ _ (hx 0 (Nat.zero_le _)) hq').trans_eq (by simp)
  have hy : en y ≤ 1 := (down_short f).trans hf
  have hr := dot_tail hx hy hX he hN q rfl
  have ha : f ⬝ᵥ v = y ⬝ᵥ (q-G v N 0 *ᵥ q) + y ⬝ᵥ (G v N 0 *ᵥ q) := by
    rw [← dotProduct_add,sub_add_cancel,hq]
    unfold y
    rw [adjoint,up_symm,mulVec_mulVec,left,one_mulVec]
    exact (hankel_singleton f v hz).symm
  rw [ha]
  apply (scalar_square _ _).trans
  have hge : (1:ℝ) ≤ (4^d:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [h0,hr,mul_le_mul_of_nonneg_left hge (add_nonneg he.le hX),
    mul_nonneg he.le (sq_nonneg ((4:ℝ)^d))]

theorem dot_bound
    (hx : ∀ m ≤ N, en ((stem Z d * G v N m)ᵀ *ᵥ f) ≤ (16:ℝ)^m * X)
    (hf : en f ≤ 1) (hv : en v ≤ 1) (hz : f (empty Z d) = 0)
    (hX : 0 ≤ X) (he : 0 < ε) (hN : 1 ≤ 16^N * ε) :
    (f ⬝ᵥ v)^2 ≤ 130*((4:ℝ)^d)^2*(ε+X) := by
  apply dot_bound_down _ hf hv hz hX he hN
  intro m hm
  have h := hx m hm
  rwa [G_stem v hm,transpose_mul,G_symm,down_symm,← mulVec_mulVec] at h

end LogRank.Square.Fast.Arc
