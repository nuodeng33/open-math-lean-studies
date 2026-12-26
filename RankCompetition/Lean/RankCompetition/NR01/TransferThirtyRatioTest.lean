module

public import RankCompetition.NR01.TransferThirtyAngles

/-! The joint identity for two terminal triples fails its
residue test for every possible pair of middle moves. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Thirty

def allowed (i : ℕ) : Prop := 0 < i ∧ i < 28 ∧ i ≠ 3 ∧ i ≠ 14

instance (i : ℕ) : Decidable (allowed i) := by unfold allowed;infer_instance

def lhs (i j : ℕ) : ℕ :=
  gr 6 * gr 2 * gr (i+1) * gr (j+1) +
  gr 3 * gr 4 * (gr (i+2) * gr (j+1) + gr (j+2) * gr (i+1))

def rhs (i j : ℕ) : ℕ :=
  gr 3 * (gr 5 * gr (i+1) * gr (j+1) + gr 5 * gr (j+1) * gr (i+1))

theorem barred {i j : ℕ} (hi : allowed i) (hj : allowed j) :
    lhs i j % 421 ≠ rhs i j % 421 := by
  have ht : (List.range 28).all (fun u => (List.range 28).all fun v =>
      !decide (allowed u ∧ allowed v) || decide (lhs u v % 421 ≠ rhs u v % 421)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp ht _ (List.mem_range.mpr hi.2.1)) _
    (List.mem_range.mpr hj.2.1)
  simpa [hi,hj] using h

theorem unique_middle {i : Site} (hne : (29:Site) ≠ i) (h : alike 3 29 i.val = true) : i = 14 := by
  exact (by decide +kernel : ∀ t : Site, (29:Site) ≠ t → alike 3 29 t.val = true → t = 14) i hne h

noncomputable section

def Ratio (r : ℝ) (i : Site) :=
  value 5*value (i+1) = r*value 2*value (i+1)+value 4*value (i+2)

theorem no_joint {i j : Site} {r s : ℝ} (hi : allowed i.val) (hj : allowed j.val)
    (hr : Ratio r i) (hs : Ratio s j) (he : value 6 = r*value 3 + s*value 3) : False := by
  have hh :=
    ((((reduction 6).mul (reduction 2)).mul (reduction (i+1))).mul (reduction (j+1))).add
      (((reduction 3).mul (reduction 4)).mul
        (((reduction (i+2)).mul (reduction (j+1))).add ((reduction (j+2)).mul (reduction (i+1)))))
  have hk := (reduction 3).mul ((((reduction 5).mul (reduction (i+1))).mul (reduction (j+1))).add
    (((reduction 5).mul (reduction (j+1))).mul (reduction (i+1))))
  have hm := hh.transfer hk (by
    unfold sample
    unfold Ratio at hr hs
    unfold value at hr hs he
    linear_combination 16*slack 30 0 2*slack 30 0 (i+1)*slack 30 0 (j+1)*he -
      16*slack 30 0 3*slack 30 0 (j+1)*hr - 16*slack 30 0 3*slack 30 0 (i+1)*hs)
  have hu : (lhs i.val j.val : ZMod 421) = (rhs i.val j.val : ZMod 421) := by
    unfold lhs rhs
    push_cast
    exact hm
  apply barred hi hj
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hu

end

end RankCompetition.NR01.Odd.Thirty
