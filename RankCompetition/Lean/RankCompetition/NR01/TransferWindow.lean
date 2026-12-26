module

public import RankCompetition.NR01.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Work on a single interval of length n, without identifying the ends.
The row grid has offset one half relative to the column grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
namespace RankCompetition.NR01.Transfer


def gap (i j : ℕ) : ℝ := |(i : ℝ) + 1 / 2 - j|

def weight (M d : ℝ) : ℝ := if M ≤ d then 1 / d ^ 3 else 0

def harmonic (M d : ℝ) : ℝ := if M ≤ d then 1 / d else 0

def cellCost (d : ℝ) : ℝ := 1 / (d + 1) ^ 3

/-- A finite sampling of separated, constant density profiles on two unit meshes. -/
def CellBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, a i * b j ≤ (max 0 (gap i j - 1)) ^ 2) →
    ∑ i, ∑ j, a i * b j * cellCost (gap i j) ≤ C * n

variable {n : ℕ} {M d : ℝ}

lemma gap_nonneg (i j : ℕ) : 0 ≤ gap i j := abs_nonneg _

lemma gap_le_n (i j : Fin n) : gap i j ≤ (n : ℝ) := by
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  unfold gap
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]

lemma gap_triangle (i j k l : ℕ) : gap k l ≤ gap i l + gap i j + gap k j := by
  unfold gap
  rw [show (k:ℝ)+1/2-l = ((i:ℝ)+1/2-l) + (-((i:ℝ)+1/2-j)) + ((k:ℝ)+1/2-j) by ring]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [← abs_neg ((i:ℝ)+1/2-j)]
  exact abs_add_le _ _

lemma weight_nonneg (hM : 0 < M) (x : ℝ) : 0 ≤ weight M x := by
  unfold weight
  split
  next h =>
    have : 0 < x := hM.trans_le h
    positivity
  · rfl

lemma harmonic_eq (M d : ℝ) : d^2 * weight M d = harmonic M d := by
  unfold weight harmonic
  split
  · by_cases h : d = 0
    · simp [h]
    · field_simp
  · simp

/-- A primitive for the two opposite directions of the grid. -/
def diff (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - f (t-1) + (f (-t) - f (-t-1))

lemma diff_nonneg {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) : 0 ≤ diff f t :=
  add_nonneg (sub_nonneg.mpr (hf (by linarith))) (sub_nonneg.mpr (hf (by linarith)))

lemma telescope (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    ∑ j : Fin n, diff f (x-j.val) =
      f x - f (x-n) + (f ((n:ℝ)-x-1) - f (-x-1)) := by
  rw [Fin.sum_univ_eq_sum_range (f := fun j : ℕ => diff f (x-j))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold diff
    push_cast
    ring_nf

def logUp (M t : ℝ) := log (max (M-1) t)
def logLow (M t : ℝ) := log (max (M+1) (t+1))
def cubeUp (M t : ℝ) := -(1 / (max (M-1) t)^2)

lemma logUp_mono (hM : 2 ≤ M) : Monotone (logUp M) := by
  intro a b h
  unfold logUp
  exact Real.log_le_log (lt_of_lt_of_le (by linarith : 0 < M-1)
    (le_max_left _ _)) (max_le_max_left _ h)

lemma cubeUp_mono (hM : 2 ≤ M) : Monotone (cubeUp M) := by
  intro a b h
  have hpos : 0 < max (M-1) a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  unfold cubeUp
  exact neg_le_neg (one_div_le_one_div_of_le (sq_pos_of_pos hpos)
    (pow_le_pow_left₀ hpos.le (max_le_max_left _ h) 2))

lemma log_diff_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y)/y := by
  rw [← log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

lemma harmonic_pos_bound (hM : 2 ≤ M) (ht : M ≤ d) :
    1/d ≤ logUp M d - logUp M (d-1) := by
  unfold logUp
  rw [max_eq_right (by linarith : M-1 ≤ d), max_eq_right (by linarith : M-1 ≤ d-1)]
  have e := log_diff_le (by linarith : 0 < d-1) (by linarith : 0 < d)
  rw [show d-1-d = -1 by ring, neg_div] at e
  linarith

lemma cube_pos_bound (hM : 2 ≤ M) (ht : M ≤ d) :
    1/d^3 ≤ cubeUp M d - cubeUp M (d-1) := by
  unfold cubeUp
  rw [max_eq_right (by linarith : M-1 ≤ d), max_eq_right (by linarith : M-1 ≤ d-1)]
  have h1 : 0 < d-1 := by linarith
  have h0 : 0 < d := by linarith
  field_simp
  nlinarith [sq_nonneg (d-1)]

lemma two_directions {f w : ℝ → ℝ} (hf : Monotone f)
    (hb : ∀ t, M ≤ t → w t ≤ f t - f (t-1))
    (hz : ∀ t, t < M → w t = 0) (t : ℝ) : w |t| ≤ diff f t := by
  rcases lt_or_ge |t| M with h | h
  · rw [hz _ h]
    exact diff_nonneg hf t
  · have h₁ := hb _ h
    unfold diff
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h₁ ⊢
      linarith [hf (show -t-1 ≤ -t by linarith)]
    · rw [abs_of_nonpos ht] at h₁ ⊢
      linarith [hf (show t-1 ≤ t by linarith)]

lemma harmonic_le_diff (hM : 2 ≤ M) (t : ℝ) :
    harmonic M |t| ≤ diff (logUp M) t := by
  apply two_directions (logUp_mono hM)
  · intro x hx
    rw [harmonic, ite_eq_left hx]
    exact harmonic_pos_bound hM hx
  · intro x hx
    rw [harmonic, ite_eq_right hx.not_ge]

lemma weight_le_diff (hM : 2 ≤ M) (t : ℝ) :
    weight M |t| ≤ diff (cubeUp M) t := by
  apply two_directions (cubeUp_mono hM)
  · intro x hx
    rw [weight, ite_eq_left hx]
    exact cube_pos_bound hM hx
  · intro x hx
    rw [weight, ite_eq_right hx.not_ge]

lemma diff_le_harmonic (hM : 2 ≤ M) (t : ℝ) :
    diff (logLow M) t ≤ harmonic M |t| := by
  have p : ∀ x : ℝ, 0 ≤ x → diff (logLow M) x ≤ harmonic M x := by
    intro x hx
    unfold diff logLow
    rw [max_eq_left (by linarith : -x + 1 ≤ M+1),
      max_eq_left (by linarith : -x-1 + 1 ≤ M+1), sub_self, add_zero,
      show x-1+1=x by ring]
    rcases lt_or_ge x M with h | h
    · rw [harmonic, ite_eq_right h.not_ge, max_eq_left (by linarith : x+1 ≤ M+1),
        max_eq_left (by linarith : x ≤ M+1), sub_self]
    · rw [harmonic, ite_eq_left h, max_eq_right (by linarith : M+1 ≤ x+1)]
      have e := log_diff_le (by linarith : 0 < x+1) (by linarith : 0 < x)
      rw [show x+1-x=1 by ring] at e
      linarith [Real.log_le_log (by linarith : 0 < x) (le_max_right (M+1) x)]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact p t ht
  · rw [abs_of_nonpos ht, show diff (logLow M) t = diff (logLow M) (-t) by
      unfold diff; rw [neg_neg, add_comm]]
    exact p (-t) (neg_nonneg.mpr ht)

variable {x : ℝ}

lemma one_axis_harmonic (n : ℕ) (hM : 2 ≤ M) (hn : M ≤ n)
    (hx : -1 ≤ x) (hy : x ≤ n) :
    ∑ j : Fin n, harmonic M |x-j.val| ≤ 2*log n := by
  refine (Finset.sum_le_sum fun j _ => harmonic_le_diff hM (x-j.val)).trans ?_
  rw [telescope]
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have le : ∀ t : ℝ, t ≤ n → logUp M t ≤ log n := fun t ht =>
    logUp_mono hM ht |>.trans (by unfold logUp; rw [max_eq_right (by linarith : M-1 ≤ n)])
  have ge : ∀ t : ℝ, 0 ≤ logUp M t := fun t =>
    Real.log_nonneg ((show 1 ≤ M-1 by linarith).trans (le_max_left _ _))
  linarith [le x hy, le (n-x-1) (by linarith), ge (x-n), ge (-x-1)]

lemma one_axis_cube (n : ℕ) (hM : 2 ≤ M) (x : ℝ) :
    ∑ j : Fin n, weight M |x-j.val| ≤ 8 / M^2 := by
  refine (Finset.sum_le_sum fun j _ => weight_le_diff hM (x-j.val)).trans ?_
  rw [telescope]
  have h0 : 0 < M := by linarith
  have le : ∀ t : ℝ, cubeUp M t ≤ 0 := by
    intro t
    unfold cubeUp
    exact neg_nonpos.mpr (by positivity)
  have ge : ∀ t : ℝ, -(4 / M^2) ≤ cubeUp M t := by
    intro t
    unfold cubeUp
    have : M/2 ≤ max (M-1) t :=
      (show M/2 ≤ M-1 by linarith).trans (le_max_left _ _)
    have e := one_div_le_one_div_of_le (sq_pos_of_pos (half_pos h0))
      (pow_le_pow_left₀ (half_pos h0).le this 2)
    rw [show 1/(M/2)^2 = 4/M^2 by ring] at e
    exact neg_le_neg e
  rw [show (8:ℝ) / M^2 = 2 * (4 / M^2) by ring]
  linarith [le x, le (n-x-1), ge (x-n), ge (-x-1)]

lemma row_harmonic_bound (hM : 2 ≤ M) (hn : M ≤ n) (i : Fin n) :
    ∑ j : Fin n, harmonic M (gap i j) ≤ 2*log n := by
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  exact one_axis_harmonic n hM hn (by linarith [Nat.cast_nonneg (α := ℝ) i.val]) (by linarith)

lemma gap_swap (i j : ℕ) : gap i j = |((j:ℝ)-1/2)-i| := by
  unfold gap
  rw [← abs_neg, show -((i:ℝ)+1/2-j) = (j:ℝ)-1/2-i by ring]

lemma col_harmonic_bound (hM : 2 ≤ M) (hn : M ≤ n) (j : Fin n) :
    ∑ i : Fin n, harmonic M (gap i j) ≤ 2*log n := by
  have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  simp_rw [gap_swap]
  exact one_axis_harmonic n hM hn (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) (by linarith)

lemma row_cube_bound (hM : 2 ≤ M) (i : Fin n) :
    ∑ j : Fin n, weight M (gap i j) ≤ 8 / M^2 := one_axis_cube n hM _

lemma col_cube_bound (hM : 2 ≤ M) (j : Fin n) :
    ∑ i : Fin n, weight M (gap i j) ≤ 8 / M^2 := by
  simp_rw [gap_swap]
  exact one_axis_cube n hM _

lemma row_lower (hM : 2 ≤ M) (i : Fin n) :
    log ((i.val:ℝ)+1)+log ((n:ℝ)-i.val)-log 2-2*log (M+1) ≤
      ∑ j : Fin n, harmonic M (gap i j) := by
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => diff_le_harmonic hM ((i.val:ℝ)+1/2-j.val))
  rw [telescope]
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have hi0 := Nat.cast_nonneg (α := ℝ) i.val
  unfold logLow
  rw [max_eq_left (by linarith : (i.val:ℝ)+1/2-n+1 ≤ M+1),
    max_eq_left (by linarith : -((i.val:ℝ)+1/2)-1+1 ≤ M+1)]
  have h₁ := Real.log_le_log (show 0 < (i.val:ℝ)+1 by linarith)
    (show (i.val:ℝ)+1 ≤ max (M+1) ((i.val:ℝ)+1/2+1) by
      exact le_trans (by linarith) (le_max_right _ _))
  have h₂ := Real.log_le_log (show 0 < ((n:ℝ)-i.val)/2 by linarith)
    (show ((n:ℝ)-i.val)/2 ≤ max (M+1) ((n:ℝ)-((i.val:ℝ)+1/2)-1+1) by
      exact le_trans (by linarith) (le_max_right _ _))
  rw [Real.log_div (by linarith : (n:ℝ)-i.val ≠ 0) (by norm_num)] at h₂
  linarith

lemma lower_log_sum (n : ℕ) :
    n * log n - n ≤ ∑ i : Fin n, log ((i.val:ℝ)+1) := by
  rw [Fin.sum_univ_eq_sum_range (f := fun i : ℕ => log ((i:ℝ)+1))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    by_cases hz : n = 0
    · subst n; norm_num
    have hn : 0 < (n:ℝ) := by positivity
    have h := log_diff_le (by linarith : 0 < (n:ℝ)+1) hn
    rw [show (n:ℝ)+1-n=1 by ring] at h
    have h' := (le_div_iff₀ hn).mp h
    nlinarith

lemma lower_reverse_sum (n : ℕ) :
    n * log n - n ≤ ∑ i : Fin n, log ((n:ℝ)-i.val) := by
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n))]
  convert lower_log_sum n using 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have e : ((Fin.revPerm i).val:ℝ)+(i.val:ℝ)+1=n := by
    exact_mod_cast (show (Fin.revPerm i).val+i.val+1=n by
      simp [Fin.revPerm, Fin.rev]; omega)
  congr 1
  linarith

lemma total_lower (n : ℕ) (hM : 2 ≤ M) :
    n * (2*log n - 2 - log 2 - 2*log (M+1)) ≤
      ∑ i : Fin n, ∑ j : Fin n, harmonic M (gap i j) := by
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => row_lower hM i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [lower_log_sum n, lower_reverse_sum n]

end RankCompetition.NR01.Transfer
