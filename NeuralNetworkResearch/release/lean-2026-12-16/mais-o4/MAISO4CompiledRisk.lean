import MAISO4Expressions
import MAISO4Mixed

/-! # A single finite piecewise-rational program for the actual tied loss -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

open SparseUniform O4FirstCap Rank

namespace E

def powerMoment (s : E ι) : {m : ℕ} → ℕ → (Fin m → E ι) → E ι → E ι
  | 0,p,_,d => d.plusPart.power p
  | m+1,p,a,d =>
    let i := (0 : Fin (m+1))
    let rest := a ∘ i.succAbove
    let u := powerMoment s p rest d
    ifZero (a i) u (s*u + (1-s) *
      ((powerMoment s (p+1) rest (a i+d) - powerMoment s (p+1) rest d) /
        ((nat p+1)*a i)))

def crossMoment (s : E ι) : {m : ℕ} → (Fin m → E ι) → E ι → Fin m → E ι
  | 0,_,_,i => i.elim0
  | _+1,a,d,i =>
    let rest := a ∘ i.succAbove
    (1-s) * ifZero (a i) (powerMoment s 1 rest d / nat 2)
      (powerMoment s 2 rest (a i+d) / (nat 2*a i) -
        (powerMoment s 3 rest (a i+d) - powerMoment s 3 rest d) /
          (nat 6*(a i).power 2))

def gram (w : Fin n → Fin m → E ι) (i j : Fin m) :=
  total fun k => w k i * w k j

def loss (s : E ι) (w : Fin n → Fin m → E ι) (b : Fin m → E ι) :=
  total fun i => (1-s)/nat 3 - nat 2*crossMoment s (gram w i) (b i) i +
    powerMoment s 2 (gram w i) (b i)

def weights (x : ι → ℝ) (w : Fin n → Fin m → E ι) : Net n m :=
  fun i j => val x (w i j)

variable (x : ι → ℝ) {s : E ι} (hs : 0 ≤ val x s) (hu : val x s ≤ 1)

include hs hu in
theorem val_powerMoment (p : ℕ) (hp : 0 < p) (a : Fin m → E ι) (d : E ι) :
    val x (powerMoment s p a d) = moment (val x s) p (val x ∘ a) (val x d) := by
  induction m generalizing p d with
  | zero => rw [powerMoment,val_power,val_plusPart,moment_zero hs hu]; rfl
  | succ m ih =>
    rw [powerMoment,moment_step hs hu hp _ _ 0]
    simp only [val_ifZero,val_add,val_sub,val_mul,val_div,val_nat,val_one,
      ih p hp,ih (p+1) (by omega)]
    rfl

include hs hu in
theorem val_crossMoment (a : Fin m → E ι) (d : E ι) (i : Fin m) :
    val x (crossMoment s a d i) = mixed (val x s) (val x ∘ a) (val x d) i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [crossMoment,mixed_step hs hu]
    simp only [val_ifZero,val_add,val_sub,val_mul,val_div,val_nat,val_one,val_power,
      val_powerMoment x hs hu 1 (by decide),val_powerMoment x hs hu 2 (by decide),
      val_powerMoment x hs hu 3 (by decide),Nat.cast_ofNat]
    rfl

theorem val_gram (w : Fin n → Fin m → E ι) (i : Fin m) :
    val x ∘ gram w i = ((weights x w).transpose * weights x w) i := by
  funext j
  simp [gram,Matrix.mul_apply,weights]

include hs hu in
theorem val_loss (w : Fin n → Fin m → E ι) (b : Fin m → E ι) :
    val x (loss s w b) = tiedRisk (val x s) (weights x w) (val x ∘ b) := by
  rw [loss,val_total,tied_total]
  apply Finset.sum_congr rfl
  intro i _
  rw [row,err_exact hs hu]
  simp only [val_add,val_sub,val_div,val_one,val_nat,Nat.cast_ofNat,val_mul,
    val_crossMoment x hs hu,val_powerMoment x hs hu 2 (by decide),val_gram,Function.comp_apply]

end E
#print axioms E.val_loss

end
end MAIS.O4.Select
