module

public import RankCompetition.TR05.FanReserve

/-!
A numerical sufficient condition. If the total angular dimension
off one axis is at most 2^k, then 168k+224 other modes suffice.
The further estimate uses a common bound outside that one axis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

open Confluence.Band
variable {h k l : ℕ}

theorem scale (hh : 2 ≤ h) (he : h ≤ 2^k) :
    reserve h ^ 3 * 3^(8*(3*k+4)) < 4^(8*(3*k+4)) := by
  let t := 3*k+4
  have h₁ : reserve h < 2^t := by
    calc
      _ ≤ 12*h^3 := reserve_le hh
      _ ≤ 12*(2^k)^3 := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left he _)
      _ < 16*(2^k)^3 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2^t := by unfold t;rw [Nat.mul_comm 3 k,pow_add,pow_mul];ring
  calc
    _ < (2^t)^3 * 3^(8*t) := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left h₁ (by decide)) (by positivity)
    _ = (2^3*3^8)^t := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm t 3]
    _ ≤ (4^8)^t := Nat.pow_le_pow_left (by decide) _
    _ = 4^(8*t) := (pow_mul _ _ _).symm

theorem scale_step (l : ℕ) : 393+168*(12+2*l) ≤ 2^(12+l) := by
  induction l with
  | zero => decide
  | succ i ih => rw [← add_assoc,pow_succ];omega

theorem scale_bound (hl : 12+2*l ≤ k) : (393+168*k)*2^l ≤ 2^k := by
  induction k, hl using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul_right (2^l) (scale_step l)
    rwa [← pow_add,show 12+l+l=12+2*l by omega] at h
  | succ i _ ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)

theorem tail_bound {i : Fin d} (hb : ∀ j, j ≠ i → n j ≤ 2^l+1)
    (hd : 2241+336*l ≤ d) :
    height n (univ.erase i) ≤ 2^((d-225)/168) := by
  let k := (d-225)/168
  have hm := scale_bound (l:=l) (k:=k) (by unfold k;omega)
  refine le_trans ?_ hm
  have h₁ : (univ.erase i).card + 1 = d := by simpa using card_erase_add_one (mem_univ i)
  apply le_trans _ (Nat.mul_le_mul_right (2^l) (show (univ.erase i).card ≤ 393+168*k by
    unfold k;omega))
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => Nat.sub_le_iff_le_add.mpr (hb j (mem_erase.mp hj).1)

end RankCompetition.TR05.Fan
