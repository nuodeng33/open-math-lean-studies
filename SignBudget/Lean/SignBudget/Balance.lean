module

public import SignBudget.Continuity

@[expose] public section

/-!
# Bounded distance to one rational slope

For a positive continuous branch of an algebraic relation, two distinct
monomials become comparable at every sufficiently large logarithmic width.
Connectedness prevents a change of slope when the possible slopes separate.
-/

set_option autoImplicit false
open Polynomial Filter Topology Set Finset
open scoped Polynomial
noncomputable section
namespace SignBudget.Growth

abbrev Pair := ℕ × ℕ
abbrev Terms := Finset Pair

def value (a : Pair → ℝ) (y t : ℝ) (i : Pair) :=
  a i * Real.exp (-t) ^ i.2 * y ^ i.1

theorem expand {n : ℕ} {P : ℕ → Poly} (hn : ∃ j ≤ n, P j ≠ 0) :
    ∃ (S : Terms) (a : Pair → ℝ), S.Nonempty ∧ (∀ i ∈ S, a i ≠ 0) ∧
      ∀ y t, (∑ i ∈ S, value a y t i) =
        ∑ j ∈ range (n+1), (P j).eval (Real.exp (-t)) * y ^ j := by
  let J := range (n+1)
  let a := fun i : Pair => (P i.1).coeff i.2
  let k := (J.sup fun j => (P j).natDegree) + 1
  have hk (j : ℕ) (hj : j ∈ J) : (P j).natDegree < k :=
    Nat.lt_succ_of_le (le_sup (f := fun j => (P j).natDegree) hj)
  let T := J ×ˢ range k
  refine ⟨T.filter (fun i => a i ≠ 0),a,?_,fun _ h => (mem_filter.mp h).2,?_⟩
  · obtain ⟨j,hj,h⟩ := hn
    have hJ := mem_range_succ_iff.mpr hj
    exact ⟨(j,(P j).natDegree),mem_filter.mpr
      ⟨mem_product.mpr ⟨hJ,mem_range.mpr (hk j hJ)⟩,leadingCoeff_ne_zero.mpr h⟩⟩
  intro y t
  rw [sum_filter_of_ne (fun i _ h => by
    intro hz
    simp [value,hz] at h)]
  unfold T
  rw [sum_product]
  apply sum_congr rfl
  intro j hj
  have he : (P j).eval (Real.exp (-t)) =
      ∑ i ∈ range k, (P j).coeff i * Real.exp (-t) ^ i := by
    apply Eq.trans (congrArg (Polynomial.eval _) ((P j).as_sum_range' k (hk j hj)))
    simp only [eval_finsetSum,eval_monomial]
  rw [he,sum_mul]
  rfl

variable {S : Terms} {a : Pair → ℝ} {y t : ℝ}

private theorem compare (hne : S.Nonempty) (v : Pair → ℝ)
    (hv : ∀ i ∈ S, v i ≠ 0) (he : ∑ i ∈ S, v i = 0) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      |Real.log (v i) - Real.log (v j)| ≤ Real.log S.card := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun i => |v i|) hne
  have hs : ∑ k ∈ S.erase i, v k = -v i :=
    add_eq_zero_iff_eq_neg.mp ((sum_erase_add _ _ hi).trans he)
  have hn : (S.erase i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty] at hs
    exact hv _ hi (neg_eq_zero.mp hs.symm)
  obtain ⟨j,hj,hk⟩ := (S.erase i).exists_max_image (fun i => |v i|) hn
  have hj' := mem_of_mem_erase hj
  have h₁ : |v i| ≤ (S.card:ℝ) * |v j| := calc
    |v i| = |∑ k ∈ S.erase i, v k| := by rw [hs,abs_neg]
    _ ≤ ∑ k ∈ S.erase i, |v k| := abs_sum_le_sum_abs _ _
    _ ≤ (S.erase i).card • |v j| := sum_le_card_nsmul _ _ _ hk
    _ ≤ (S.card:ℝ) * |v j| := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
        (abs_nonneg _)
  have h₂ := Real.log_le_log (abs_pos.mpr (hv i hi)) h₁
  have h₃ := Real.log_le_log (abs_pos.mpr (hv j hj')) (hm j hj')
  rw [Real.log_mul (by exact_mod_cast (card_pos.mpr hne).ne') (abs_ne_zero.mpr (hv j hj')),
    Real.log_abs,Real.log_abs] at h₂
  rw [Real.log_abs,Real.log_abs] at h₃
  exact ⟨i,hi,j,hj',(ne_of_mem_erase hj).symm, by rw [abs_of_nonneg (sub_nonneg.mpr h₃)]; linarith⟩

def bound (S : Terms) (a : Pair → ℝ) : ℝ :=
  Real.log S.card + 2 * ∑ i ∈ S, |Real.log (a i)|

def slope (i j : Pair) : ℚ := ((j.2:ℚ) - i.2) / ((i.1:ℚ) - j.1)

theorem line_at (hne : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0)
    (hy : 0 < y) (ht : bound S a < t) (he : ∑ i ∈ S, value a y t i = 0) :
    ∃ q ∈ (S ×ˢ S).image (fun ij => slope ij.1 ij.2),
      |Real.log y + q*t| ≤ bound S a := by
  have hb : 0 ≤ bound S a :=
    add_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hv (i : Pair) (hi : i ∈ S) : value a y t i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ha i hi) (by positivity)) (by positivity)
  obtain ⟨i,hi,j,hj,hne',hd⟩ := compare hne _ hv he
  have hh (i : Pair) (hi : i ∈ S) : Real.log (value a y t i) =
      Real.log (a i) - i.2*t + i.1*Real.log y := by
    unfold value
    rw [Real.log_mul (mul_ne_zero (ha i hi) (by positivity)) (by positivity),
      Real.log_mul (ha i hi) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp]
    ring
  rw [hh i hi,hh j hj] at hd
  have hs (i : Pair) (hi : i ∈ S) : |Real.log (a i)| ≤ ∑ j ∈ S, |Real.log (a j)| :=
    single_le_sum (f := fun j => |Real.log (a j)|) (fun _ _ => abs_nonneg _) hi
  have h : |((i.1:ℝ)-j.1)*Real.log y + ((j.2:ℝ)-i.2)*t| ≤ bound S a := by
    unfold bound
    rw [abs_le] at hd ⊢
    obtain ⟨hi₁,hi₂⟩ := abs_le.mp (hs i hi)
    obtain ⟨hj₁,hj₂⟩ := abs_le.mp (hs j hj)
    constructor <;> linarith
  have gap {a b : ℕ} (h : a ≠ b) : (1:ℝ) ≤ |(a:ℝ)-b| := by
    rcases lt_or_gt_of_ne h with h|h
    · have : (a:ℝ)+1 ≤ b := by exact_mod_cast h
      linarith [neg_le_abs ((a:ℝ)-b)]
    · have : (b:ℝ)+1 ≤ a := by exact_mod_cast h
      linarith [le_abs_self ((a:ℝ)-b)]
  have hij : i.1 ≠ j.1 := by
    intro heq
    have hne₂ : j.2 ≠ i.2 := fun e => hne' (Prod.ext heq e.symm)
    rw [heq,sub_self,zero_mul,zero_add,abs_mul,abs_of_pos (hb.trans_lt ht)] at h
    nlinarith [gap hne₂]
  refine ⟨_,mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩,?_⟩
  change |Real.log y + (slope i j:ℝ)*t| ≤ _
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) (gap hij))
  rw [← abs_mul, mul_add, ← mul_assoc]
  have eh : ((i.1:ℝ)-j.1)*(slope i j:ℝ) = (j.2:ℝ)-i.2 := by
    unfold slope
    push_cast
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hij : (i.1:ℝ) ≠ j.1))]
  rwa [eh]


/-- A continuous real graph cannot cross gaps between finitely many strips. -/
theorem select_line (A : Finset ℚ) (f : ℝ → ℝ) (C₀ : ℝ)
    (hc : ContinuousOn f (Ioi 0))
    (hb : ∀ᶠ t in atTop, ∃ a ∈ A, |f t + (a:ℝ) * t| ≤ C₀) :
    ∃ a ∈ A, ∀ᶠ t in atTop, |f t + (a:ℝ)*t| ≤ C₀ := by
  have sep : ∀ᶠ t : ℝ in atTop, ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      2*C₀ + 1 < |(a:ℝ)-b| * t := by
    apply (eventually_all_finset A).mpr
    intro a _
    apply (eventually_all_finset A).mpr
    intro b _
    by_cases h : a = b
    · exact Eventually.of_forall fun _ hab => False.elim (hab h)
    have h' : 0 < |(a:ℝ)-b| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast h))
    filter_upwards [eventually_gt_atTop ((2*C₀+1)/|(a:ℝ)-b|)] with t ht _
    rwa [mul_comm _ t, ← div_lt_iff₀ h']
  obtain ⟨x,hx⟩ := eventually_atTop.mp ((hb.and sep).and (eventually_gt_atTop (0:ℝ)))
  obtain ⟨a,ha,hx'⟩ := (hx x le_rfl).1.1
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop x] with t ht
  have jump (y : ℝ) (hy : x ≤ y) (h : C₀ < |f y+(a:ℝ)*y|) :
      C₀+1 < |f y+(a:ℝ)*y| := by
    obtain ⟨⟨⟨b,hb,h'⟩,hd⟩,hp⟩ := hx y hy
    have hab : a ≠ b := by intro h; subst b; linarith
    have h₁ := hd a ha b hb hab
    rw [← abs_of_pos hp, ← abs_mul,sub_mul,
      show (a:ℝ) * y - b * y = (f y + (a:ℝ)*y) - (f y + (b:ℝ)*y) by ring] at h₁
    linarith [abs_sub (f y + (a:ℝ)*y) (f y + (b:ℝ)*y)]
  by_contra! hn
  have c : ContinuousOn (fun t => |f t + (a:ℝ)*t|) (Icc x t) := by
    have hsub : Icc x t ⊆ Ioi 0 := fun y hy => (hx y hy.1).2
    exact ((hc.mono hsub).add (continuousOn_const.mul continuousOn_id)).abs
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc ht c
    (show C₀+1 ∈ Icc |f x + (a:ℝ)*x| |f t+(a:ℝ)*t| from
      ⟨by linarith,(jump t ht hn).le⟩)
  change |f y + (a:ℝ)*y| = C₀+1 at he
  exact (jump y hy.1 (by linarith)).ne he.symm

theorem bounded_log (hne : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0)
    {u : ℝ → ℝ} (hp : ∀ t > (0:ℝ), 0 < u t) (hc : ContinuousOn u (Ioi 0))
    (he : ∀ t > (0:ℝ), ∑ i ∈ S, value a (u t) t i = 0) :
    ∃ q : ℚ, ∀ᶠ t in atTop, |Real.log (u t) + (q:ℝ) * t| ≤ bound S a := by
  have hlog : ContinuousOn (fun t => Real.log (u t)) (Ioi 0) :=
    hc.log fun x hx => (hp x hx).ne'
  let A := (S ×ˢ S).image (fun ij => slope ij.1 ij.2)
  obtain ⟨q,_,hq⟩ := select_line A _ (bound S a) hlog (by
    filter_upwards [eventually_gt_atTop (bound S a),eventually_gt_atTop (0:ℝ)] with t ht ht'
    exact line_at hne ha (hp _ ht') ht (he _ ht'))
  exact ⟨q,hq⟩

end SignBudget.Growth
