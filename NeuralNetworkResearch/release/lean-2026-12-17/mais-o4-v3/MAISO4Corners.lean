import MAISO4Mixed
import MAISO4SingleRow
/-! # Exact dense row moments, from cubical corner differences
Signed off-target coordinates are reflected algebraically within the
finite difference. No absolute-continuity or missing-face assumption. -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

open MeasureTheory SparseUniform O4FirstCap Rank

def delta (k : ℕ) (b c d : ℝ) : ℝ :=
  relu (c+(b+d))^k - relu (b+d)^k - (relu (c+d)^k - relu d^k)

def corners (k : ℕ) (b c d : ℝ) : ℝ := delta k b c d / (b*c)

theorem corners_pos (k : ℕ) (b c d : ℝ) :
    corners k b c d = corners k |b| |c| (d+min b 0+min c 0) := by
  unfold corners delta
  rcases le_total 0 b with hb|hb <;> rcases le_total 0 c with hc|hc <;>
    simp only [abs_of_nonneg, abs_of_nonpos, min_eq_right, min_eq_left, hb, hc,
      add_zero,neg_mul,mul_neg,div_neg,neg_neg] <;>
    ring_nf

theorem corners_mom {k : ℕ} (hk : 0 < k) (g : X 2) (d : ℝ)
    (hb : g 0 ≠ 0) (hc : g 1 ≠ 0) :
    moment 0 k g d = corners (k+2) (g 0) (g 1) d / (((k:ℝ)+1)*((k:ℝ)+2)) := by
  rw [moment_step le_rfl zero_le_one hk g d 0,if_neg hb]
  have h : (g ∘ (0 : Fin 2).succAbove) 0 ≠ 0 := hc
  simp_rw [moment_step le_rfl zero_le_one (Nat.succ_pos k) (g ∘ (0:Fin 2).succAbove) _ 0,
    if_neg h,moment_zero le_rfl zero_le_one]
  unfold corners delta
  simp only [sub_zero, zero_mul,one_mul,zero_add,Nat.cast_succ]
  change ((relu (g 1 + (g 0 + d)) ^ (k+2) - relu (g 0 + d) ^ (k+2)) /
    ((↑k+1+1)*g 1) - (relu (g 1+d) ^ (k+2) - relu d ^ (k+2)) /
    ((↑k+1+1)*g 1)) / ((↑k+1)*g 0) = _
  field_simp
  ring

#print axioms corners_pos
#print axioms corners_mom

def H (a b c d : ℝ) := delta 5 b c (a+d) - delta 5 b c d
def M (a b c d : ℝ) := 5*a*delta 4 b c (a+d) - H a b c d

theorem raw (g : X 3) (d : ℝ) (i : Fin 3) (ha : 0 < g i)
    (hb : g (i.succAbove 0) ≠ 0) (hc : g (i.succAbove 1) ≠ 0) :
    let a := g i
    let b := g (i.succAbove 0)
    let c := g (i.succAbove 1)
    let e := d + min b 0 + min c 0
    moment 0 2 g d = H a |b| |c| e / (60*a*|b| * |c|) ∧
    mixed 0 g d i = M a |b| |c| e / (120*a^2*|b| * |c|) := by
  dsimp only
  rw [moment_step le_rfl zero_le_one (by decide : 0 < 2) g d i,
    mixed_step le_rfl zero_le_one g d i]
  simp only [if_neg ha.ne',zero_mul,zero_add,sub_zero,one_mul]
  have hp (j : ℕ) (hj : 0 < j) (v : ℝ) := corners_mom hj (g ∘ i.succAbove) v hb hc
  norm_num [hp 2 (by decide),hp 3 (by decide),Function.comp_apply]
  rw [corners_pos 5 _ _ d,corners_pos 5 _ _ (g i+d),corners_pos 4 _ _ (g i+d),
    add_assoc (g i) d, add_assoc (g i)]
  unfold M H corners
  have hb' := abs_pos.mpr hb
  have hc' := abs_pos.mpr hc
  norm_num
  constructor <;> field_simp <;> ring

#print axioms raw

end
end MAIS.O4.Dense
