module

public import LogRank.GridSchedule
public import LogRank.CorrectionRate

/-! The square-root term is additive, with no charge for every
recursion level. Apply this bound also when the target clique
size has been divided by a large power of the order's logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {L : ℕ}

def sharp (R n L : ℕ) := 5*height R*overhead R n + 400000*L + 4

theorem SquareAt.sharp (e : SquareAt R D n) (hd : 0 < D) (hn : 0 < n) :
    AllBelow R (Grid.sharp R n (Nat.sqrt (R/D)+1)) := by
  let t := Nat.sqrt (R/D)+1
  have hp : 0 < t := Nat.succ_pos _
  have hR : t ≤ R+1 :=
    Nat.succ_le_succ ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
  have hj : R < D*4^height t := by
    have hs := (Nat.lt_succ_sqrt' (R/D)).trans_le (Nat.pow_le_pow_left (lt_two_height t).le 2)
    rw [← pow_mul,Nat.mul_comm _ 2,pow_mul] at hs
    rw [Nat.mul_comm D]
    exact (Nat.div_lt_iff_lt_mul hd).mp hs
  have hb := e.levels hd hn (height t)
  rw [min_eq_left (hj.le.trans (Nat.le_succ _))] at hb
  intro X Y _ _ f hf
  apply (hb X Y f hf).weaken
  have hh : height t ≤ 2*height R := by
    have := (height_mono hR).trans (height_succ R)
    have := height_pos R
    omega
  have hc := Nat.mul_le_mul_right (2*overhead R n) hh
  have ht := CorrectionPower.height_dyadic hp
  change schedule R n (height t) ≤ Grid.sharp R n t
  unfold schedule Grid.sharp
  rw [show depth R (16*n) = height R*overhead R n+4 from rfl]
  nlinarith only [hc,ht]

def target (R L : ℕ) := R/L^2+1

theorem target_mono (hp : 0 < R) (L : ℕ) : target R L ≤ 2*R := by
  have := Nat.div_le_self R (L^2)
  unfold target
  omega

theorem target_price (R : ℕ) (hL : 0 < L) : Nat.sqrt (R/target R L)+1 ≤ L := by
  have h₁ : R < target R L * L^2 :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < L^2)).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm] at h₁
  have hu := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _ : 0 < target R L)).mpr h₁
  by_contra! ht
  have h : L ≤ Nat.sqrt (R/target R L) := by omega
  have hm := Nat.le_sqrt.mp h
  rw [← sq] at hm
  exact hu.not_ge hm

theorem CliqueAt.sharp (e : CliqueAt R (target R L) n) (hL : 0 < L) :
    AllBelow R (sharp R (n+1) L) := by
  intro X Y _ _ f hf
  apply (e.square.sharp (Nat.succ_pos _) (Nat.succ_pos _) X Y f hf).weaken
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (target_price _ hL)) _) _

end LogRank.Grid
