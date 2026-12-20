module

public import CoinLine
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Xu §4. The pair (k,v) encodes c=L−k, and p=v with c skipped.
Thus the first row (k=0) has c=L and there are exactly L² valid inputs. -/
noncomputable section
open MAIS.O8PureMask
namespace MAIS.CoinLine.Mixed

abbrev Datum (L : ℕ) := Fin L × Fin L
abbrev Row := ℝ × Hidden
variable {L m : ℕ} {ε η : ℝ} {S : Net m}

def c (i : Datum L) : ℕ := L - i.1.val
def p (i : Datum L) : ℕ := if i.2.val < c i then i.2.val else i.2.val + 1
def x (i : Datum L) : Point := ((p i : ℝ), (c i : ℝ))
def label (i : Datum L) : ℝ := if p i < c i then 1 else -1
def weight (ε : ℝ) (i : Datum L) : ℝ :=
  (if i.1.val = 0 then (1 - ε) / L else 0) + ε / (L : ℝ)^2
def B (L : ℕ) : ℝ := 2 * (L : ℝ) + 1
def minWeight (L : ℕ) (ε : ℝ) : ℝ := ε / (L : ℝ)^2

theorem encoded (i : Datum L) :
    p i ≤ L ∧ 1 ≤ c i ∧ c i ≤ L ∧ p i ≠ c i ∧ (i.1.val = 0 ↔ c i = L) := by
  have := i.1.isLt
  have := i.2.isLt
  unfold p c
  split <;> omega

theorem encoding_bijective (P C : ℕ) (hP : P ≤ L) (hc : 1 ≤ C) (hC : C ≤ L) (hne : P ≠ C) :
    ∃! i : Datum L, p i = P ∧ c i = C := by
  let k : Fin L := ⟨L - C, by omega⟩
  let v : Fin L := ⟨if P < C then P else P - 1, by split <;> omega⟩
  refine ⟨(k,v), ?_, ?_⟩
  · simp only [p, c, k, v]
    split_ifs <;> omega
  · rintro ⟨a,b⟩ ⟨hp,hc'⟩
    change L - a.val = C at hc'
    change (if b.val < L - a.val then b.val else b.val + 1) = P at hp
    rw [hc'] at hp
    apply Prod.ext <;> apply Fin.ext
    · change a.val = L - C
      have ha := a.isLt
      omega
    · change b.val = (if P < C then P else P - 1)
      by_cases hb : b.val < C
      · rw [if_pos hb] at hp
        rw [if_pos (hp ▸ hb)]
        exact hp
      · rw [if_neg hb] at hp
        have hh : ¬ P < C := by omega
        rw [if_neg hh]
        omega

theorem label_sq (i : Datum L) : label i ^ 2 = 1 := by
  unfold label
  split <;> norm_num

theorem x_ip (i j : Datum L) : 1 ≤ ip (x i) (x j) :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem x_ip_pos (i j : Datum L) : 0 < ip (x i) (x j) := zero_lt_one.trans_le (x_ip i j)

theorem x_ip_upper (i : Datum L) : ip (x i) (x i) ≤ B L ^ 2 := by
  have hp : (p i : ℝ) ≤ (L : ℝ) := by exact_mod_cast (encoded i).1
  have hc : (c i : ℝ) ≤ (L : ℝ) := by exact_mod_cast (encoded i).2.2.1
  simp only [ip, x, B]
  nlinarith only [sq_le_sq' ((neg_nonpos.mpr (Nat.cast_nonneg L)).trans (Nat.cast_nonneg _)) hp,
    sq_le_sq' ((neg_nonpos.mpr (Nat.cast_nonneg L)).trans (Nat.cast_nonneg _)) hc,
    Nat.cast_nonneg (α := ℝ) L, sq_nonneg (L : ℝ)]

theorem weight_lb (hε : ε ≤ 1) (i : Datum L) : minWeight L ε ≤ weight ε i := by
  unfold minWeight weight
  apply le_add_of_nonneg_left
  split
  · exact div_nonneg (sub_nonneg.mpr hε) (Nat.cast_nonneg _)
  · exact le_rfl

theorem weight_pos (hε : 0 < ε) (h1 : ε ≤ 1) (i : Datum L) : 0 < weight ε i :=
  lt_of_lt_of_le (div_pos hε (pow_pos (Lpos i.1) 2)) (weight_lb h1 i)

theorem total_weight (hL : 0 < L) (ε : ℝ) :
    ∑ i : Datum L, weight ε i = 1 := by
  let k : Fin L := ⟨0,hL⟩
  have he (j : Fin L) : j.val = 0 ↔ j = k := by simp [k, Fin.ext_iff]
  rw [Fintype.sum_prod_type]
  simp only [weight, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have h : 0 < (L : ℝ) := by exact_mod_cast hL
  field_simp
  ring

def residual (ε : ℝ) (S : Net m) (i : Datum L) : ℝ :=
  weight ε i / (1 + Real.exp (label i * f S (x i)))

def g (u : Hidden) (i : Datum L) := gate u (x i)
def live (L : ℕ) (u : Hidden) := active (g (L := L) u)
def update (L : ℕ) (ε η : ℝ) (S : Net m) : Net m := fun j =>
  let u := (S j).2
  let a := (S j).1
  let K := live L u
  let w := fun i : Datum L => residual ε S i * label i
  (a + η * ∑ i ∈ K, w i * g u i,
   u.1 + η * a * ∑ i ∈ K, w i,
   u.2.1 + η * a * ∑ i ∈ K, w i * (x i).1,
   u.2.2 + η * a * ∑ i ∈ K, w i * (x i).2)

theorem mem_live {u : Hidden} {i : Datum L} :
    i ∈ live L u ↔ 0 < g u i := by simp [live, active]

theorem full_gate (j : Fin m) (w : Point) :
    gate (update L ε η S j).2 w = gate (S j).2 w +
      η * (S j).1 * ∑ i ∈ live L (S j).2, residual ε S i * label i * ip (x i) w := by
  simp only [update, gate, ip, mul_add, mul_one, Finset.sum_add_distrib]
  simp only [← mul_assoc, ← Finset.sum_mul]
  ring

theorem res_pos (hε : 0 < ε) (h1 : ε ≤ 1) (S : Net m) (i : Datum L) :
    0 < residual ε S i :=
  div_pos (weight_pos hε h1 i) (add_pos zero_lt_one (Real.exp_pos _))

theorem res_mass (hL : 0 < L) (hε : 0 < ε) (h1 : ε ≤ 1) (S : Net m) (u : Hidden) :
    ∑ i ∈ live L u, residual ε S i ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ live L u, weight ε i := Finset.sum_le_sum fun i _ =>
      div_le_self (weight_pos hε h1 i).le (le_add_of_nonneg_right (Real.exp_pos _).le)
    _ ≤ ∑ i : Datum L, weight ε i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => (weight_pos hε h1 i).le)
    _ = 1 := total_weight hL ε
end MAIS.CoinLine.Mixed
