module

public import LocalFlags.Main

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

/-- One selected ordinary gate. The larger input may have
degree zero and the lifted degree need not equal the product degree. -/
structure Row where
  a : ℕ
  z : ℕ
  step : a < z

namespace Row

def x (p : Row) := spread p.a p.z
def y (p : Row) := level p.z
def h (p : Row) := min p.x (1-p.x)
def ρ (p : Row) := profile p.a p.z
def rim (p : Row) := band (p.y-p.h/32) p.y
def E (p q : Row) := overlap p.ρ q.ρ
def G (p q : Row) := overlap p.rim q.rim
def dev (p q : Row) := ∫ t, p.ρ t * |q.ρ t - p.E q|

variable (p q : Row)

lemma pos : 0 < p.z := Nat.zero_lt_of_lt p.step
lemma range : p.x ∈ Set.Icc (0:ℝ) 1 := spread_range p.step
lemma spread_le : p.h ≤ p.x := min_le_left ..
lemma gap_le : p.h ≤ 1-p.x := min_le_right ..
lemma height : 0 ≤ p.h := le_min p.range.1 (sub_nonneg.mpr p.range.2)
lemma height_le : p.h ≤ 1 := p.spread_le.trans p.range.2
lemma unit : (∫ t, p.ρ t) = 1 := profile_mass p.step
lemma density : Density p.y p.ρ := profile_density p.step
lemma bounds (t : ℝ) : 0 ≤ p.ρ t ∧ p.ρ t ≤ 1 := p.density.bounds t
lemma int : Integrable p.ρ := p.density.integrable
lemma square : Integrable (fun t => p.ρ t ^ 2) := by
  simpa only [sq] using p.density.product _ p.int
lemma middle : p.ρ = strip p.y p.x := rfl

lemma left (le : q.z ≤ p.a) : q.y ≤ p.y-p.x := by
  have hp := q.pos
  rw [x,spread]
  split
  · unfold y
    rw [width,sub_sub_cancel]
    exact level_le hp le
  next far =>
    have h₂ := level_le (show 0 < 2*q.z by omega) (show 2*q.z ≤ p.z by omega)
    rw [level_mul (by decide) hp,level_two] at h₂
    unfold y
    linarith only [h₂]

lemma E_nonneg : 0 ≤ p.E q := integral_nonneg fun t =>
  mul_nonneg (p.bounds t).1 (q.bounds t).1

lemma E_le : p.E q ≤ 1 := p.density.overlap_le q.density

lemma flip : p.E q = q.E p := by
  unfold E overlap
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _)

lemma earlier (le : q.z ≤ p.a) : p.E q ≤ 1/2 := q.density.earlier p.range (p.left q le)

lemma low (le : q.z ≤ p.a) : p.E q ≤ 1-p.x := by
  have cmp := q.density.upper_pair p.range (p.left q le)
  have cap : max (q.y-(p.y+p.x-2)) 0 ≤ 2*(1-p.x) :=
    max_le (by linarith only [p.left q le]) (by linarith only [p.range.2])
  change 2*p.E q ≤ _ at cmp
  linarith only [cmp,cap]

lemma early (le : q.z ≤ p.a) (small : p.a+q.z ≤ p.z) : p.E q = 0 := by
  apply q.density.disjoint p.range.2
  exact profile_start q.pos (show q.z ≤ threshold p.a p.a p.z by unfold threshold;omega)
    le_rfl

end Row

end
end MultiplicationBudget.StableProfiles
