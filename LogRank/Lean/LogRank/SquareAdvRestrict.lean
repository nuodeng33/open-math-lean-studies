module

public import LogRank.SquareAdvBase
public import LogRank.SquareAdvEmbed
public import LogRank.JetAdvLift

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X Z L : Type} [Fintype Z] {d : ℕ}

theorem restrict_probe [Fintype L] (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (H : Matrix (Key (W Z d) d) L ℝ) (hc : Moment.Contractive H)
    (hpos : ∀ i, H.col i ∈ positive (widen z R S) x) :
    Moment.Contractive ((J Z d)ᵀ*H) ∧
    Angle.mass ((J Z d)ᵀ*H) ≤ Angle.mass H ∧
    ∀ i, ((J Z d)ᵀ*H).col i ∈ positive z x := by
  have hp := (J_contractive Z d).trans
  refine ⟨?_,?_,fun i => J_positive z R S x (hpos i)⟩
  · intro v
    rw [Moment.test,← mulVec_mulVec]
    exact (hp _).trans (hc v)
  simpa only [one_mul] using (cost_one hp).frobenius H

theorem positive_fixed (z : X → Z → ℝ) (x : X) (H : Matrix (Key Z d) L ℝ)
    (hpos : ∀ i, H.col i ∈ positive z x) : F (d := d) z x * H = H := by
  ext a i
  obtain ⟨hm,he⟩ := (mem_positive z x).mp (hpos i)
  exact congrFun (F_fix z x hm he) a

theorem read_chain_old {s : ℕ} (u : Fin s → Key (W Z d) d → ℝ) :
    (J Z d)ᵀ *ᵥ mixChain u = mixChain (fun i => (J Z d)ᵀ *ᵥ u i) := by
  induction s with
  | zero =>
    rw [mixChain,mixChain,J_one]
  | succ s ih =>
    rw [chain_step,J_mix,ih,chain_step]

theorem read_old (H : Matrix (Key (W Z d) d) L ℝ)
    (f : Key Z d → ℝ) (s : ℕ) (y : Tape L s) :
    read ((J Z d)ᵀ * H) f s y = read H (J Z d *ᵥ f) s y := by
  rw [read,read,dotProduct_comm (J Z d *ᵥ f),adjoint,read_chain_old,dotProduct_comm]
  rfl

theorem spread_slice {I : Type} (p : Matrix (Key Z d) I ℝ) (w : Key Z d) (i : I) :
    (spread p).col (w,i) = slice (p.col i) w := rfl


theorem measure_old {I : Type} [Fintype I] [Fintype L] (H : Matrix (Key (W Z d) d) L ℝ)
    (p : Matrix (Key Z d) I ℝ) (s : ℕ) :
    measure ((J Z d)ᵀ * H) p s = measure H (J Z d * p) s := by
  rw [measure,measure]
  refine sum_congr rfl fun i _ => congrArg en ?_
  exact funext (read_old H (p.col i) s)

end LogRank.Square
