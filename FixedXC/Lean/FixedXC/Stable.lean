module

public import FixedXC.Label
public import PolygonXC.ShareDictionary

/-! Representation on a band with a fixed dominant coordinate.
The representation remains exact after reserving up to half the absolute
value of each coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Share

variable {r : ℕ} {u v w c : Row r} {p : Fin r} {Q : ℝ}

def rest (u v : Row r) (p j : Fin r) :=
  if j = p then 0 else env u v p p j

theorem Between.small (h : Between Q u v w) (hQ : 0 < Q) (hQ' : 4*r ≤ Q)
    (hu : ∀ i, 0 < u i) (hw : ∀ i, 0 < w i) (p : Fin r) :
    ∑ j, w j * rest u v p j ≤ w p / 4 := by
  have hb (j) : w j * rest u v p j ≤ w p / Q := by
    by_cases hj : j = p
    · simp only [rest,hj, ite_true,mul_zero]
      exact (div_pos (hw _) hQ).le
    rw [le_div_iff₀ hQ,rest,ite_eq_right hj,env,div_self (hu _).ne',one_mul]
    linarith only [h p j hj]
  calc
    _ ≤ ∑ _j : Fin r, w p / Q := Finset.sum_le_sum fun j _ => hb j
    _ = r * (w p / Q) := by simp
    _ ≤ w p / 4 := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hQ' (hw p).le]

theorem major_nonneg (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) (hp : Major u c p) (hq : Major v c p)
    (hs : ∑ j, w j * rest u v p j ≤ w p/4) (h : 0 ≤ eval w c) : 0 ≤ c p := by
  by_contra! hn
  have hb (j) : w j * c j ≤ w j * rest u v p j * |c p| +
      if j = p then w p * c p else 0 := by
    by_cases he : j = p
    · simp [he,rest]
    rw [ite_eq_right he, add_zero, rest, ite_eq_right he, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (env_bound hu hv hp hq j)) (hw j).le
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hh
  have hi := mul_le_mul_of_nonneg_right hs (abs_nonneg (c p))
  rw [abs_of_neg hn] at hi hh
  unfold eval at h
  linarith only [hi,hh,h,mul_neg_of_pos_of_neg (hw p) hn]

def kept (w u v : Row r) (p : Fin r) : ℝ :=
  w p/2 - 2 * ∑ j, w j * rest u v p j

def pay (u v c d : Row r) (p j : Fin r) : ℝ :=
  c j - d j + (2 * rest u v p j * c p - if j = p then c p/2 else 0)

theorem pay_nonneg (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hp : Major u c p) (hq : Major v c p) (hc : 0 ≤ c p)
    {d : Row r} (hd : ∀ j, d j ≤ |c j|/2) (j) : 0 ≤ pay u v c d p j := by
  by_cases hj : j = p
  · have h := hd p
    rw [abs_of_nonneg hc] at h
    simp only [pay,hj,rest,ite_true, mul_zero,zero_mul]
    linarith
  have he := env_bound hu hv hp hq j
  rw [abs_of_nonneg hc] at he
  simp only [pay,rest,ite_eq_right hj]
  linarith only [he,hd j,neg_le_abs (c j), abs_nonneg (c j)]

theorem stable_identity (w u v c d : Row r) (p : Fin r) :
    eval w c - eval w d = kept w u v p * c p + ∑ j, w j * pay u v c d p j := by
  simp only [pay,kept,eval,mul_add, mul_sub, mul_ite, mul_zero,
    Finset.sum_add_distrib,Finset.sum_sub_distrib, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have he : (∑ j, w j * (2 * rest u v p j * c p)) =
      2 * (∑ j, w j * rest u v p j) * c p := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [he]
  ring

end FixedXC
