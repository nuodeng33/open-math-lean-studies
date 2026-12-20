module

public import MAISO8PureMask
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Coin line, ε = 0, as in Xu, Finite decisions, §§1–3 (v1).
The leading coordinate of each input is the constant 1; the pair stores (p,c).
The hidden vector still has all three coordinates. Each sum uses the old state. -/
open MAIS.O8PureMask
noncomputable section
namespace MAIS.CoinLine

abbrev Point := ℝ × ℝ
abbrev Hidden := ℝ × ℝ × ℝ
abbrev Net (m : ℕ) := Fin m → ℝ × Hidden

variable {L m : ℕ}
def train (i : Fin L) : Point := ((i.val : ℝ), (L : ℝ))
def probe (L : ℕ) : Point := ((((L + 1) / 2 : ℕ) : ℝ), 0)
def ip (x y : Point) : ℝ := 1 + x.1 * y.1 + x.2 * y.2
def gate (u : Hidden) (x : Point) : ℝ := u.1 + u.2.1 * x.1 + u.2.2 * x.2
def z (u : Hidden) (i : Fin L) : ℝ := gate u (train i)
def mask (L : ℕ) (u : Hidden) := active (z (L := L) u)

def term (S : Net m) (j : Fin m) (x : Point) : ℝ :=
  (S j).1 * max (gate (S j).2 x) 0
def f (S : Net m) (x : Point) : ℝ := ∑ j, term S j x
def beta (S : Net m) (i : Fin L) : ℝ :=
  1 / ((L : ℝ) * (1 + Real.exp (f S (train i))))

/-- Every active point has y = 1 and ω = 1 / L. The strict mask omits ties. -/
def step (L : ℕ) (η : ℝ) (S : Net m) : Net m := fun j =>
  let u := (S j).2
  let a := (S j).1
  let K := mask L u
  (a + η * ∑ i ∈ K, beta S i * z u i,
   u.1 + η * a * ∑ i ∈ K, beta S i,
   u.2.1 + η * a * ∑ i ∈ K, beta S i * (train i).1,
   u.2.2 + η * a * ∑ i ∈ K, beta S i * (train i).2)

def recruited (L : ℕ) (S : Net m) : Prop :=
  ∃ (j : Fin m) (i : Fin L), 0 < (S j).1 ∧ 0 < z (S j).2 i
def dead (L : ℕ) (S : Net m) : Prop :=
  ∀ (j : Fin m) (i : Fin L), z (S j).2 i ≤ 0

variable {η : ℝ} {S : Net m}

theorem mem_mask {u : Hidden} {i : Fin L} :
    i ∈ mask L u ↔ 0 < z u i := by simp [mask, active]

theorem mask_empty {u : Hidden} (h : ∀ i : Fin L, z u i ≤ 0) :
    mask L u = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi => (h i).not_gt (mem_mask.mp hi)

theorem row_fixed {j : Fin m} (h : ∀ i : Fin L, z (S j).2 i ≤ 0) :
    step L η S j = S j := by simp [step, mask_empty h]

theorem frozen (h : dead L S) : step L η S = S :=
  funext fun j => row_fixed (h j)

theorem readout_eq (j : Fin m) :
    (step L η S j).1 = (S j).1 + η * ∑ i ∈ mask L (S j).2, beta S i * z (S j).2 i :=
  rfl

theorem readout_relu (j : Fin m) :
    (step L η S j).1 =
      (S j).1 + η * ∑ i : Fin L, beta S i * max (z (S j).2 i) 0 := by
  rw [readout_eq, mask, active, Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : 0 < z (S j).2 i
  · simp [hi, max_eq_left hi.le]
  · simp [hi, max_eq_right (le_of_not_gt hi)]

theorem gate_eq (j : Fin m) (x : Point) :
    gate (step L η S j).2 x = gate (S j).2 x +
      η * (S j).1 * ∑ i ∈ mask L (S j).2, beta S i * ip (train i) x := by
  simp only [step, gate, ip, mul_add, mul_one, Finset.sum_add_distrib]
  simp only [← mul_assoc, ← Finset.sum_mul]
  ring

theorem Lpos (i : Fin L) : 0 < (L : ℝ) := by
  exact_mod_cast Nat.zero_lt_of_lt i.isLt

theorem beta_pos (S : Net m) (i : Fin L) : 0 < beta S i := by
  unfold beta
  have := Lpos i
  positivity

theorem ip_ge_one {x : Point} (hx : 0 ≤ x.1) (hy : 0 ≤ x.2) (i : Fin L) :
    1 ≤ ip (train i) x :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hx))
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hy))

theorem ip_train (i k : Fin L) : 1 ≤ ip (train i) (train k) :=
  ip_ge_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) i

theorem ip_probe (i : Fin L) : 1 ≤ ip (train i) (probe L) :=
  ip_ge_one (Nat.cast_nonneg _) le_rfl i

theorem readout_le (L : ℕ) (hη : 0 ≤ η) (S : Net m) (j : Fin m) :
    (S j).1 ≤ (step L η S j).1 := by
  rw [readout_eq]
  exact le_add_of_nonneg_right (mul_nonneg hη (Finset.sum_nonneg
    fun i hi => mul_nonneg (beta_pos S i).le (mem_mask.mp hi).le))

theorem gate_sum_nonneg (S : Net m) (j : Fin m) {x : Point}
    (hx : ∀ i : Fin L, 1 ≤ ip (train i) x) :
    0 ≤ ∑ i ∈ mask L (S j).2, beta S i * ip (train i) x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (beta_pos S i).le (zero_le_one.trans (hx i))

theorem gate_le (hη : 0 ≤ η) {j : Fin m} (ha : 0 ≤ (S j).1) {x : Point}
    (hx : ∀ i : Fin L, 1 ≤ ip (train i) x) :
    gate (S j).2 x ≤ gate (step L η S j).2 x := by
  rw [gate_eq]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hη ha) (gate_sum_nonneg S j hx))

theorem gate_ge (hη : 0 ≤ η) {j : Fin m} (ha : (S j).1 ≤ 0) {x : Point}
    (hx : ∀ i : Fin L, 1 ≤ ip (train i) x) :
    gate (step L η S j).2 x ≤ gate (S j).2 x := by
  rw [gate_eq]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hη ha) (gate_sum_nonneg S j hx))

theorem term_le (hη : 0 ≤ η) (S : Net m) (j : Fin m) {x : Point}
    (hx : ∀ i : Fin L, 1 ≤ ip (train i) x) :
    term S j x ≤ term (step L η S) j x := by
  have a := readout_le L hη S j
  unfold term
  rcases le_total 0 (S j).1 with ha | ha
  · exact (mul_le_mul_of_nonneg_left (max_le_max (gate_le hη ha hx) le_rfl) ha).trans (mul_le_mul_of_nonneg_right a (le_max_right _ _))
  · exact (mul_le_mul_of_nonpos_left (max_le_max (gate_ge hη ha hx) le_rfl) ha).trans
      (mul_le_mul_of_nonneg_right a (le_max_right _ _))

theorem term_nonpos (h : ¬recruited L S) (j : Fin m) (i : Fin L) :
    term S j (train i) ≤ 0 := by
  by_cases hi : 0 < z (S j).2 i
  · exact mul_nonpos_of_nonpos_of_nonneg
      (not_lt.mp fun ha => h ⟨j, i, ha, hi⟩) (le_max_right _ _)
  · change (S j).1 * max (z (S j).2 i) 0 ≤ 0
    simp [max_eq_right (not_lt.mp hi)]

theorem beta_lb (h : ¬recruited L S) (i : Fin L) :
    1 / (2 * (L : ℝ)) ≤ beta S i := by
  have hf : f S (train i) ≤ 0 := Finset.sum_nonpos fun j _ => term_nonpos h j i
  have hL := Lpos i
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hf) hL.le]

end MAIS.CoinLine
