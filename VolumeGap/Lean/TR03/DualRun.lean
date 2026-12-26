module

public import TR03.DualStep
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

variable {r m : ℕ}

def acc (X : Matrix ν ι ℝ) (f : Fin m → ν) (w : Fin m → ℝ) : Sq ι :=
  ∑ j, w j • vecMulVec (X (f j)) (X (f j))

def low (r m : ℕ) : ℝ := 4*r/3 - m
def high (r m : ℕ) : ℝ := 16*r+8*m

omit [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] in
theorem acc_cons (X : Matrix ν ι ℝ) (f : Fin m → ν) (w : Fin m → ℝ) (i : ν) (t : ℝ) :
    acc X (Fin.cons i f) (Fin.cons t w) = t • vecMulVec (X i) (X i) + acc X f w := by
  simp [acc,Fin.sum_univ_succ]

omit [DecidableEq ν] in
theorem run [Nonempty ι] [Nonempty κ] {X : Matrix ν ι ℝ} {Y : Matrix ν κ ℝ}
    (hx : Xᵀ*X=1) (hy : Yᵀ*Y=1) (hr : Fintype.card ι = r) (hk : Fintype.card κ = 2*r)
    (m : ℕ) :
    ∃ f : Fin m → ν, ∃ w : Fin m → ℝ, Positive w ∧
      (low r m • (1 : Sq ι) + acc X f w).PosDef ∧
      (high r m • (1 : Sq κ) - acc Y f w).PosDef ∧
      ((low r m • (1 : Sq ι) + acc X f w)⁻¹).trace ≤ 3/4 ∧
      ((high r m • (1 : Sq κ) - acc Y f w)⁻¹).trace ≤ 1/8 := by
  induction m with
  | zero =>
    have hp : (0:ℝ) < r := Nat.cast_pos.mpr (hr ▸ Fintype.card_pos (α := ι))
    have hl : 0 < low r 0 := by unfold low; push_cast; linarith
    have hu : 0 < high r 0 := by unfold high; push_cast; linarith
    refine ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    simp only [acc,univ_eq_empty,sum_empty,add_zero,sub_zero]
    refine ⟨PosDef.one.smul hl,PosDef.one.smul hu,?_⟩
    rw [inverse_scaled PosDef.one hl,inverse_scaled PosDef.one hu,inv_one,inv_one,
      trace_smul,trace_smul,trace_one,trace_one,hr,hk,smul_eq_mul,smul_eq_mul]
    simp only [low,high,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat,sub_zero,mul_zero,add_zero]
    constructor <;> field_simp <;> norm_num
  | succ m ih =>
    obtain ⟨f,w,hw,ha,hb,hta,htb⟩ := ih
    obtain ⟨i,t,ht,ha',hb',hta',htb'⟩ := step hx hy ha hb hta htb
    refine ⟨Fin.cons i f,Fin.cons t w,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using ht
      | succ j => simpa using hw j
    have hl : low r (m+1) = low r m - 1 := by simp [low]; ring
    have hu : high r (m+1) = high r m + 8 := by simp [high]; ring
    have he : low r (m+1) • (1:Sq ι) + acc X (Fin.cons i f) (Fin.cons t w) =
        low r m • (1:Sq ι) + acc X f w - 1 + t • vecMulVec (X i) (X i) := by
      rw [hl,sub_smul,one_smul,acc_cons]
      abel
    have hh : high r (m+1) • (1:Sq κ) - acc Y (Fin.cons i f) (Fin.cons t w) =
        high r m • (1:Sq κ) - acc Y f w + (8:ℝ) • (1:Sq κ) - t • vecMulVec (Y i) (Y i) := by
      rw [hu,add_smul,acc_cons]
      abel
    rw [he,hh]
    exact ⟨ha',hb',hta',htb'⟩

end TR03.Dual
