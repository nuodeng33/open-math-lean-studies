module

public import LogRank.CoupledEvent

/-! Pass from total error, with no restriction on the overlap of
the exceptions, to a Hamming ball of actual sign patterns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def defects (s : I → X → ℝ) (x y : X) :=
  univ.filter fun i => s i x ≠ s i y

def close (s : I → X → ℝ) (k : ℕ) (x : X) :=
  univ.filter fun y => (defects s x y).card ≤ k

variable {s c : I → X → ℝ} {L : Matrix X X ℝ} {n d k : ℕ}

omit [Fintype X] in
theorem discrepancy (s : I → X → ℝ) (x y : X) (a : ℝ) :
    (defects s x y).card * a =
      ∑ i, if s i x = s i y then (0:ℝ) else a := by
  rw [defects,← nsmul_eq_mul,← sum_const,sum_filter]
  simp only [ne_eq,ite_not]

theorem close_sum (s : I → X → ℝ) (L : Matrix X X ℝ) (k : ℕ) :
    (k+1:ℝ) * (mass L - event L (close s k)) ≤ ∑ i, errors L (s i) := by
  simp only [mass_sum,event,close,sum_filter,← sum_sub_distrib,
    Finset.mul_sum,errors]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_le_sum
  intro x _
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_le_sum
  intro y _
  rw [← discrepancy]
  split
  · rw [sub_self,mul_zero]
    positivity
  rw [sub_zero]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast Nat.lt_of_not_ge ‹_›

def within (s c : I → X → ℝ) (n k : ℕ) :=
  unpaid (fair X) c n ≤ (k+1:ℝ)/2 ∨
    ∃ b : I → ℝ, (∀ i, (b i)^2 = 1) ∧ sideLoss (fair X) s c b n ≤ (k+1:ℝ)/2

theorem Bridge.expected_loss (h : Bridge (fair X) (n*t) z L)
    (hs : decides s) (hc : ∀ i x, Separates (kernel t z) x (s i) (c i x))
    (he : within s c n k) : (∑ i, errors L (s i)) ≤ (k+1:ℝ)/2 := by
  have hp : ∀ i : X, 0 ≤ fair X i := fun i => by unfold fair; positivity
  rcases he with he|⟨b,hb,he⟩
  · exact le_trans (sum_le_sum fun i _ => h.compound n hp (hs i) (hc i)) he
  apply le_trans _ he
  rw [sideLoss,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hu := h.one_side hp (hs i) (fun x => (hc i x).times n) (b i) (hb i)
  simpa only [show ∀ w, 1+4 * repeated n w = (1+4*w)^n from
    fun w => by unfold repeated; ring] using hu

theorem cluster [Nonempty X] (ht : 0 ≤ t) (hd : affordable z (n*t) d)
    (hs : decides s) (hc : ∀ i x, Separates (kernel t z) x (s i) (c i x))
    (he : within s c n k) :
    ∃ x, Fintype.card X ≤ 8 * (Fintype.card Z+1)^d * (close s k x).card := by
  have ht' : 0 ≤ n*t := by positivity
  obtain ⟨L,h⟩ := bridge ht' z (fair X)
  have hh := (close_sum s L k).trans (h.expected_loss hs hc he)
  rw [h.mass (fair_law X)] at hh
  apply h.large_event ht' hd
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k+1)
  linarith only [hh]

end LogRank.Angle
