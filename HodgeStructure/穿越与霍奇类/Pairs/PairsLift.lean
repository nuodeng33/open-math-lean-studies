import PairsLower

noncomputable section
namespace RootBudget
open Polynomial
variable {K : Type} [Field K]
variable {n m : ℕ} {a b c : K[X]}

variable {r : ℕ} {p q u : ℕ → K[X]} {s : K[X]}

def radial (a : K[X]) (j : ℕ) : K[X] := C (a.coeff j) * X^j

theorem radialLimit (hm : a.natDegree ≤ m) : Cap n m (radial a) := by
  intro i _
  by_cases he : i ≤ m
  · exact (natDegree_C_mul_X_pow_le _ _).trans he
  · rw [radial,coeff_eq_zero_of_natDegree_lt (hm.trans_lt (Nat.lt_of_not_ge he)), map_zero,
      zero_mul,natDegree_zero]
    exact Nat.zero_le _

theorem radialGood (h : a.eval 0 ≠ 0) : radial a 0 ≠ 0 := by
  rw [radial,coeff_zero_eq_eval_zero,pow_zero,mul_one]
  exact fun e => h (C_injective (e.trans (map_zero C).symm))

theorem radialJet (h : X^n ∣ a - s*b) : Jet n s (radial a) (radial b) := by
  intro j hj
  have he := X_pow_dvd_iff.mp h j hj
  rw [coeff_sub,sub_eq_zero,coeff_mul] at he
  rw [radial,he,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hi := Finset.mem_antidiagonal.mp hz
  rw [map_mul,radial,←hi,pow_add]
  ring

def Moves (n m : ℕ) (s : K[X]) :=
  ∃ p q, q 0 ≠ 0 ∧ Jet n s p q ∧ Cap n m p ∧ Cap n m q

def Shares (n m : ℕ) (s : K[X]) :=
  ∃ p q u, q 0 ≠ 0 ∧ Jet n s p q ∧ Jet n s q u ∧
    Cap n m p ∧ Cap n m q ∧ Cap n m u

theorem moves_iff [NeZero (2:K)] (hs : IsRootJet n s) (hn : 1 ≤ n) :
    Moves n m s ↔ n ≤ 2*m+1 := by
  constructor
  · rintro ⟨p,q,hq,h,hp,hb⟩
    have hh := movingLower hs hn hq h hp hb
    omega
  · intro h
    obtain ⟨a,b,hg,ha,hb⟩ := (singleCost K hn).mpr h
    exact ⟨_,_,radialGood hg.2.1,radialJet (rootDivide hs hg),radialLimit ha,radialLimit hb⟩

theorem shares_iff [NeZero (2:K)] (hs : IsRootJet n s) (hn : 2 ≤ n) :
    Shares n m s ↔ n ≤ 2*m := by
  constructor
  · rintro ⟨p,q,u,hq,h,g,hp,hb,hu⟩
    have hh := sharedLower hs hn hq h g hp hb hu
    omega
  · intro h
    obtain ⟨a,b,c,hg,ha,hb,hc⟩ := (sharedCost K hn).mpr h
    exact ⟨_,_,_,radialGood hg.1.2.1,radialJet (rootDivide hs hg.1),
      radialJet (rootDivide hs hg.2.1),radialLimit ha,radialLimit hb,radialLimit hc⟩


end RootBudget
