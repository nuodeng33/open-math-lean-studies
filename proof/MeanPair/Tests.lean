module

public import MeanPair.Division
public import MeanPair.Root

/-! MEAN-PAIR. The three residue functions as finite polynomial formulas in ordinary coefficients. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

def resR (M D : ℝ[X]) := (M-D*quotient 12 M D).coeff 11

def resB (M : ℝ[X]) := (M-(octic M)^2).coeff 7 / 2

def resC (M D : ℝ[X]) := (D-octic M*quotient 8 D (octic M)).coeff 7

def firstLocus (M D : ℝ[X]) := ∃ A : ℝ[X], A.natDegree ≤ 4 ∧ (M-D*A).natDegree ≤ 10

def secondLocus (M D : ℝ[X]) :=
  ∃ S L : ℝ[X], S.Monic ∧ S.natDegree = 8 ∧ L.Monic ∧ L.natDegree = 4 ∧
    (M-S^2).natDegree ≤ 6 ∧ (D-S*L).natDegree ≤ 6

def eitherLocus (M D : ℝ[X]) := resR M D = 0 ∨ resB M = 0 ∧ resC M D = 0

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

lemma resR_iff (hm : Top 16 M) (hd : Top 12 D) :
    resR M D = 0 ↔ firstLocus M D := by
  obtain ⟨ha,he⟩ := div_four hm hd (by decide)
  constructor
  · intro h
    exact ⟨_,ha.cap,reduce_row he h⟩
  rintro ⟨a,_,h⟩
  rw [resR,quotient_unique hm hd (by decide) (h.trans_lt (by decide))]
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide))

lemma resBC_iff (hm : Top 16 M) (hd : Top 12 D) :
    resB M = 0 ∧ resC M D = 0 ↔ secondLocus M D := by
  obtain ⟨hs,he⟩ := octic_spec hm
  obtain ⟨hl,hq⟩ := div_four hd hs (by decide)
  constructor
  · rintro ⟨hb,hc⟩
    exact ⟨_,_,hs.monic,hs.degree,hl.monic,hl.degree,reduce_row he
      (by unfold resB at hb;linarith),reduce_row hq hc⟩
  rintro ⟨s,l,sm,sd,_,_,he,hq⟩
  have hs' := Top.of_monic sm sd
  have eq := octic_unique hm hs' (he.trans (by decide))
  refine ⟨?_,?_⟩
  · rw [resB,eq,coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 6 < 7)),zero_div]
  rw [resC,eq,quotient_unique hd hs' (by decide) (hq.trans_lt (by decide))]
  exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide))

lemma either_iff (hm : Top 16 M) (hd : Top 12 D) :
    eitherLocus M D ↔ firstLocus M D ∨ secondLocus M D :=
  or_congr (resR_iff hm hd) (resBC_iff hm hd)

end
end MultiplicationBudget.MeanPair
