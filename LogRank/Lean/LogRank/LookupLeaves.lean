module

public import LogRank.TestsOnLaws

/-! For lookup, a leaf is specified by the column and the
answer. Both its frequencies can be read off the expectation
vectors on pairs of probability laws. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable {S : Potential X Y}

def liftIndex (i : Fin r) : Fin (2^height r) :=
  i.castLE (lt_two_height r).le

def reply (r : ℕ) (b : Bool) (j : Fin (2^height r)) (x : Bits r) : ℝ :=
  if hj : j.val < r then if x ⟨j.val,hj⟩ = b then 1 else 0 else 0

theorem reply_bit (b : Bool) (j x) : reply r b j x = 0 ∨ reply r b j x = 1 := by
  unfold reply
  split_ifs <;> simp

def packet (r : ℕ) (b : Bool) : Pieces (colorMatrix (lookup (r := r)) b) (2^height r) where
  L := reply r b
  R j i := point (liftIndex i) j
  left j x := by rcases reply_bit b j x with h|h <;> simp [h]
  right j i := by unfold point;split <;> simp
  sum x y := by
    simp only [point,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
    cases h : x y <;> cases b <;> simp [colorMatrix_apply,reply,liftIndex,lookup,h]

theorem packet_bin (r : ℕ) (b : Bool) : Binary (packet r b) := by
  refine ⟨reply_bit b,?_⟩
  intro i j
  simp only [packet,point]
  split <;> simp

def chosen (r : ℕ) :=
  both (packet r) (4*((height r:ℝ)+1))

theorem chosen_ready (r : ℕ) : Ready lookup (chosen r) (8*((height r:ℝ)+1)) := by
  have hh (b) : Relative (colorMatrix lookup b) (2^height r) (packet r b).estimate :=
    ⟨fun _ _ => (packet r b).entropy,fun {_} _ _ _ _ => (packet r b).pay⟩
  have ht := combine (hh true) (hh false)
  refine ⟨ht,fun b z hz hs => ?_⟩
  have hv := hs.trans (step_range _).2
  refine ⟨hz,by linarith,by_controls (other ht b) ⟨hz.le,by linarith⟩,?_,?_⟩
  · intro x x' y ha hb
    rw [chosen,row_both (packet_bin r) z x x' y b,change (packet_bin r) z ha hb]
    exact small_entropy hz hs
  intro x y y' ha hb
  rw [chosen,col_both (packet_bin r) z x y y' b,change (packet_bin r) z ha hb]
  exact small_entropy hz hs

theorem packet_formula (b : Bool) (p : Bits r → ℝ) (q : Fin r → ℝ) :
    (packet r b).estimate p q = ∑ j, charge (avg p (reply r b j))
      (avg q (fun i => point (liftIndex i) j)) := rfl

end LogRank.Corners
