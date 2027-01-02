module

public import LogRank.JadeCombined
public import LogRank.FoldRead
public import LogRank.FoldKernelWeighted
public import LogRank.SquareAdvBase

/-! Only the original columns need to be read back from a larger alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


theorem unit_columns (e : Z ↪ V) (d : ℕ) : (inject d e)ᵀ * inject d e = 1 := by
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec,inject_left,one_mulVec]

theorem recover_columns (e : Z ↪ V) (A : Op Z d) (f : Coef Z d) (s : ℕ) :
    en (read A f s) ≤ en (read (A * (inject d e)ᵀ) f s) := by
  let F : Tape (Key Z d) s ↪ Tape (Key V d) s :=
    ⟨fun y i => along d e (y i),
      fun _ _ he => funext fun i => (along d e).injective (congrFun he i)⟩
  have hc (a : Key Z d) : (A * (inject d e)ᵀ).col (along d e a) = A.col a := by
    funext i
    simp [Matrix.mul_apply,inject,mul_ite]
  have he : (fun y => read (A * (inject d e)ᵀ) f s (F y)) = read A f s := by
    funext y
    change (f ⬝ᵥ mixChain (fun i => (A * (inject d e)ᵀ).col (along d e (y i)))) = _
    simp only [Square.read,hc]
  have h := en_embed F (read (A * (inject d e)ᵀ) f s)
  rwa [he] at h

theorem recover_read (e : Z ↪ V) {U : Op V d}
    (h : (inject d e)ᵀ * U = (1/2:ℝ) • H * (inject d e)ᵀ) (f : Coef Z d) (s : ℕ) :
    en (read (down Z d * H) f s) ≤
      4^s * en (read (down V d * U) (inject d e *ᵥ f) s) := by
  rw [read_inject,← Matrix.mul_assoc,down_pull,Matrix.mul_assoc,h,Matrix.smul_mul,
    Matrix.mul_smul,← Matrix.mul_assoc,read_probe_smul,en_factor,← mul_assoc,
    ← pow_mul,Nat.mul_comm s 2,pow_mul,← mul_pow,
    show (4:ℝ)*(1/2)^2 = 1 by norm_num,one_pow,one_mul]
  exact recover_columns e _ _ _

end LogRank.Skylark
