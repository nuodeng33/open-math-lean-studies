module

public import LogRank.CornerMenus

/-! Work at half scale. There is then room to extrapolate
past either endpoint without leaving the admissible region. -/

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

def half (p : Vec r) : Vec r := fun i => p i/2

def beyond (p p' : Vec r) : Vec r := fun i => (3*p i - p' i)/4

def bar (z : ℝ) (p p' : Vec r) : Vec r := fun i => (1-z)*p i+z*p' i

theorem half_dot (p q : Vec r) : dot (half p) q = dot p q/2 := by
  simp only [dot,half,sum_div,div_mul_eq_mul_div]

theorem dot_half (p q : Vec r) : dot p (half q) = dot p q/2 := by
  simp only [dot,half,sum_div,mul_div_assoc]

theorem beyond_dot (p p' q : Vec r) :
    dot (beyond p p') q = (3*dot p q - dot p' q)/4 := by
  simp only [dot,beyond,div_mul_eq_mul_div,sub_mul,mul_assoc,← sum_div,sum_sub_distrib,← mul_sum]

theorem dot_beyond (p q q' : Vec r) :
    dot p (beyond q q') = (3*dot p q - dot p q')/4 := by
  simp only [dot,beyond,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,mul_sum]
  congr 2
  exact sum_congr rfl fun i _ => by ring

theorem half_unit (hp : unit p) : unit (half p) := by
  intro i
  rw [half,abs_div]
  norm_num
  linarith [hp i]

theorem half_good (hp : Good L p) : Good L (half p) := by
  refine ⟨half_unit hp.1,fun y hy => ?_⟩
  rw [half_dot,abs_div]
  norm_num
  linarith [hp.2 y hy]

theorem scalar_beyond {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(3*a-b)/4| ≤ 1 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem beyond_unit (hp : unit p) (hp' : unit p') : unit (beyond p p') :=
  fun i => scalar_beyond (hp i) (hp' i)

theorem beyond_good (hp : Good L p) (hp' : Good L p') : Good L (beyond p p') := by
  refine ⟨beyond_unit hp.1 hp'.1,fun v hv => ?_⟩
  rw [beyond_dot]
  exact scalar_beyond (hp.2 v hv) (hp'.2 v hv)

variable {a : X → Vec r}

omit [Fintype X] [DecidableEq X] in
theorem half_polar (hq : q ∈ polar a) : half q ∈ polar a := by
  refine ⟨half_unit hq.1, fun x => ?_⟩
  rw [dot_half,abs_div]
  norm_num
  linarith [hq.2 x]

omit [Fintype X] [DecidableEq X] in
theorem beyond_polar (hq : q ∈ polar a) (hq' : q' ∈ polar a) : beyond q q' ∈ polar a := by
  refine ⟨beyond_unit hq.1 hq'.1, fun x => ?_⟩
  rw [dot_beyond]
  exact scalar_beyond (hq.2 x) (hq'.2 x)

end LogRank.Corners
