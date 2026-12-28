module

public import LogRank.LookupLeaves

/-! Extend the lookup estimate by recovering both possible bit
frequencies from the true-bit means. The invariant is an identity
on arbitrary vectors, while agreement is needed only on laws. -/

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

def frequency (p : Bits r → ℝ) (b : Bool) (j : Fin (2^height r)) :=
  if hj : j.val < r then
    let a := avg p (fun x => bitMatrix lookup x ⟨j.val,hj⟩)
    if b then a else 1-a
  else 0

def estimated (b : Bool) (p : Bits r → ℝ) (q : Fin r → ℝ) :=
  ∑ j, charge (frequency p b j) (avg q (fun i => point (liftIndex i) j))

def localValue (r : ℕ) : Potential (Bits r) (Fin r) :=
  addValue (estimated true) (estimated false) (4*((height r:ℝ)+1))

theorem reply_mean {p : Bits r → ℝ} (hp : Mass p) (b : Bool) (j) :
    avg p (reply r b j) = frequency p b j := by
  by_cases hj : j.val < r
  · have he : reply r b j = fun x => colorMatrix lookup b x ⟨j.val,hj⟩ := by
      ext x
      cases hu : x ⟨j.val,hj⟩ <;> cases b <;> simp [reply,hj,lookup,hu]
    rw [he]
    cases b
    · have hh (x : Bits r) : colorMatrix lookup false x ⟨j.val,hj⟩ =
          1-bitMatrix lookup x ⟨j.val,hj⟩ := by
        cases hu : x ⟨j.val,hj⟩ <;> simp [lookup,hu]
      simp only [frequency,hj,↓reduceDIte,hh,avg_minus,avg_const hp,Bool.false_eq_true,↓reduceIte]
    simp only [frequency,hj,↓reduceDIte,colorMatrix_true,↓reduceIte]
  simp [avg,reply,frequency,hj]

theorem local_agree (r : ℕ) : OnLaws (chosen r) (localValue r) := by
  intro p q hp _
  unfold chosen both localValue addValue
  simp only [packet_formula,reply_mean hp,estimated]

theorem local_invariant (r : ℕ) : Invariant (bitMatrix lookup) (localValue r) := by
  intro p q p' q' hp hq
  have he (b j) : frequency p b j = frequency p' b j := by
    unfold frequency
    split
    · simp only [hp]
    rfl
  have hv (i : Fin r) : bitMatrix lookup (spike i) = point i := by
    ext j
    simp [spike,lookup,point]
  have hu : q = q' := by
    ext i
    have hh := hq (spike i)
    rw [hv] at hh
    simpa [avg,point] using hh
  simp only [localValue,addValue,estimated,hu,he]

end LogRank.Corners
