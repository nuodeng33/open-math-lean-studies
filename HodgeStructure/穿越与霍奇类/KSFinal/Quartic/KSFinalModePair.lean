import KSFinalRates

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


variable (p : Parameters d)

theorem br_slot (i j : Fin 4) (hi : i ≠ j) :
    br (constantPart p) (col d i j) = (2:ℚ) • ((block p i+block p j)*col d i j) := by
  rw [total,br,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hi.symm,Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero (by
    intro k hk
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hk
    rw [block,smul_mul_assoc,mul_smul_comm,col_separate _ _ _ (Finset.mem_erase.mp h2).1 h1,
      sub_self])]
  simp only [block,zero_add,smul_mul_assoc,mul_smul_comm,add_mul,
    col_first _ _ hi,col_last _ _ hi,smul_neg,two_smul]
  abel

def mixed (d : ℚ) (i j : Fin 4) (a b : ℚ) := a • col d i j + b • col d j i

theorem br_mixed (i j : Fin 4) (hi : i ≠ j) (a b : ℚ) :
    br (constantPart p) (mixed d i j a b) =
      (2:ℚ) • ((block p i+block p j)*mixed d i j a b) := by
  have h (w v : QMat) (r : ℚ) : br w (r • v)=r • br w v := by
    rw [br,br,mul_smul_comm,smul_mul_assoc,smul_sub]
  have h' (w x y : QMat) : br w (x+y)=br w x+br w y := by
    rw [br,br,br,mul_add,add_mul]
    abel
  rw [mixed,h',h,h,br_slot p _ _ hi,br_slot p _ _ hi.symm,add_comm (block p j),
    mul_add,mul_smul_comm,mul_smul_comm,smul_add,smul_comm a (2:ℚ),smul_comm b (2:ℚ)]

def fAd := oscillate (constantPart p)
def mean (i j : Fin 4) := rate p i + rate p j
def spread (i j : Fin 4) := 4 * rate p i * rate p j

theorem mixed_frequencies (i j : Fin 4) (hi : i ≠ j) (a b : ℚ) :
    let X := mixed d i j a b
    let O := Frequency.offset (fAd p) (mean p i j)
    O X = (-2:ℚ) • (block p i * block p j * X) ∧ O (O X) = spread p i j • X :=
  osc_pair _ _ _ _ _ _ (block_square p i) (block_square p j) (block_commute p i j)
    (total_commute p i) (total_commute p j) (br_mixed p _ _ hi _ _)

end Quartic
end
end KSFinal
