module

public import LogRank.PairMomentExchange

/-! Intersect two weighted populations and allow a different spectral cut on each. The exception term does not depend on the number of probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Z] {z u v : Matrix X Z ℝ} {g h : X → ℝ}
  {P Q M : Matrix Z Z ℝ}

def Major (z : Matrix X Z ℝ) (P : Matrix Z Z ℝ) (g : X → ℝ) (t : ℝ) : Prop :=
  ∀ v : Z → ℝ, mean (fun i => g i*(v ⬝ᵥ P *ᵥ z i)^2) ≤ t*(v ⬝ᵥ v)

theorem Major.short (hd : Major z P g t) (hg : ∀ i, 0 ≤ g i) :
    opLE (outer (send P z) (send P z) g) t := by
  apply PairMoment.short
  intro v
  simp only [abs_of_nonneg (hg _)]
  exact hd _

theorem expected (hz : Band z a b ε n) (hp : Ortho P) (hg : ∀ i, 0 ≤ g i) :
    mean (fun x => quad (outer (send P z) (send P z) g) (z x)) ≤ a*mean g := by
  simp only [quad,link,← sq]
  rw [PairLaw.swap,← times]
  apply PairLaw.mono
  intro y
  have hl : mean (fun i => (z i ⬝ᵥ send P z y)^2) ≤ a := by
    simp_rw [dotProduct_comm _ (send P z y)]
    exact (hz.flat _).trans (mul_le_of_le_one_right hz.pos.le ((hp.short _).trans (hz.unit y)))
  rw [times,mul_comm a]
  exact mul_le_mul_of_nonneg_left hl (hg y)

variable [Nonempty X]

theorem bound_charge (hz : Band z a b ε n) (he : 0 ≤ ε) (ht : 0 ≤ t)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, g i * (h i)^2 ≤ 1)
    (hp : Ortho P) (hc : Major z P g t) :
    charge (send P z) g h ≤
      (a*mean g + ε*t)*mean (fun i => g i * (h i)^2) + 2*t*PairLaw.tiny n := by
  have hn (i : X) := mul_nonneg (hg i) (sq_nonneg (h i))
  have hx := hz.weighted he (hc.short hg) ht hn hh
  simp only [charge,level hp]
  exact hx.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (add_le_add_left (expected hz hp hg) _) (nn_of hn)) _)

theorem sparse (hz : Band z a b ε n) (he : 0 ≤ ε) (ht : 0 ≤ t)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, g i * (h i)^2 ≤ 1)
    (hp : Ortho P) (hq : Ortho Q) (hc : Major z P g t) (hd : Major z Q g t) :
    mass (outer (send P z) (send Q z) (fun i => g i*h i)) ≤
      (a*mean g + ε*t)*mean (fun i => g i * (h i)^2) + 2*t*PairLaw.tiny n := by
  have hv := exchange hg (send P z) (send Q z) h
  linarith only [hv,bound_charge hz he ht hg hh hp hc,bound_charge hz he ht hg hh hq hd]

end LogRank.PairMoment
