module

public import LogRank.PartialPrediction

/-! Several sign readings can be tested on the very same draw
from the square-root coupling. Either side of each cut may be used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def decides (s : I → X → ℝ) :=
  ∀ i x, s i x ^ 2 = 1

def distinguishes (s : I → X → ℝ) :=
  ∀ x y, (∀ i, s i x = s i y) → x = y

def success (L : Matrix X X ℝ) := ∑ i, (L i i)^2

variable {L : Matrix X X ℝ} {s : I → X → ℝ}

theorem error_sum (hs : distinguishes s) (L : Matrix X X ℝ) :
    mass L ≤ success L + ∑ i, errors L (s i) := by
  classical
  have he : success L = ∑ x, ∑ y, if x = y then (L x y)^2 else (0:ℝ) := by
    simp [success]
  unfold errors
  rw [mass_sum,he,sum_comm (s := (univ : Finset I)),← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm (s := (univ : Finset I)),← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases h : x = y
  · subst y; simp
  have hne : ¬ ∀ i, s i x = s i y := fun e => h (hs x y e)
  obtain ⟨i,hi⟩ := not_forall.mp hne
  simp only [ite_eq_right h,zero_add]
  have hm := single_le_sum (f := fun j => if s j x = s j y then (0:ℝ) else (L x y)^2)
    (s := univ) (fun j _ => by split <;> positivity) (mem_univ i)
  simpa only [ite_eq_right hi] using hm

theorem Bridge.mass (h : Bridge p t z L) (hp : Paths.Mass p) : Angle.mass L = 1 := by
  rw [mass_sum]
  simp only [h.rows hp.1,hp.2]

def unpaid (p : X → ℝ) (c : I → X → ℝ) (n : ℕ) :=
  ∑ i, ∑ x, p x / (1+4*c i x)^n

def sideLoss (p : X → ℝ) (s c : I → X → ℝ) (b : I → ℝ) (n : ℕ) :=
  2 * ∑ i, ∑ x, if s i x = b i then 0 else p x / (1+4*c i x)^n

theorem Bridge.simultaneous {c : I → X → ℝ} {n : ℕ}
    (h : Bridge p (n*t) z L) (hp : Paths.Mass p)
    (hs : decides s) (hd : distinguishes s)
    (hc : ∀ i x, Separates (kernel t z) x (s i) (c i x)) :
    1 ≤ success L + unpaid p c n := by
  rw [← h.mass hp]
  exact (error_sum hd L).trans (add_le_add_right
    (sum_le_sum fun i _ => h.compound n hp.1 (hs i) (hc i)) _)

theorem Bridge.oriented {c : I → X → ℝ} {n : ℕ}
    (h : Bridge p (n*t) z L) (hp : Paths.Mass p)
    (hs : decides s) (hd : distinguishes s)
    (hc : ∀ i x, Separates (kernel t z) x (s i) (c i x))
    {b : I → ℝ} (hb : ∀ i, (b i)^2 = 1) :
    1 ≤ success L + sideLoss p s c b n := by
  rw [← h.mass hp]
  refine (error_sum hd L).trans (add_le_add_right ?_ _)
  rw [sideLoss,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hu := h.one_side hp.1 (hs i)
    (fun x => (hc i x).times n) (b i) (hb i)
  simpa only [show ∀ w, 1+4 * repeated n w = (1+4*w)^n from
    fun w => by unfold repeated; ring] using hu

end LogRank.Angle
