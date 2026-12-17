module

public import MAISO6Spectrum

@[expose] public section

/-! Uniform off-axis estimate via 2-by-2 minors of the actual quadratic slice.
Every off-pivot entry, multiplied by the pivot, is a signed minor:
at least one of the other two entries is zero. -/
namespace MAIS.O6
open Matrix
noncomputable section

abbrev Table (p : ℕ) := Matrix (Fin p) (Fin p) ℝ
abbrev Inputs (p : ℕ) := Fin p ⊕ Fin p
variable {p : ℕ}

def slice (E : Table p) : Matrix (Inputs p) (Inputs p) ℝ :=
  fromBlocks (diagonal fun i => ∑ j, E i j) E Eᵀ (diagonal fun j => ∑ i, E i j)

theorem symmetric (E : Table p) : (slice E).IsHermitian := by
  unfold IsHermitian
  ext (i|i) (j|j) <;> simp [slice,diagonal_apply,eq_comm] <;> split_ifs with h <;> simp_all

def fro (E : Table p) := Real.sqrt (∑ i, ∑ j, E i j ^ 2)

def axes (p : ℕ) : Set (Table p) :=
  {V | ∃ i j, ∀ k l, k ≠ i ∨ l ≠ j → V k l = 0}

/-- Distance in the paper's Frobenius metric, not the max-entry matrix norm. -/
def axisDistance (E : Table p) := sInf ((fun V => fro (E - V)) '' axes p)

theorem fro_bound {E : Table p} {M : ℝ} (hm : 0 ≤ M) (h : ∀ i j, |E i j| ≤ M) :
    fro E ≤ p*M := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin p, ∑ _j : Fin p, M^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
    _ = _ := by simp; ring

theorem distance_bound {E : Table p} {M : ℝ} (hm : 0 ≤ M) (i j : Fin p)
    (h : ∀ k l, k ≠ i ∨ l ≠ j → |E k l| ≤ M) :
    axisDistance E ≤ p*M := by
  let V : Table p := Matrix.of fun k l => if k=i ∧ l=j then E k l else 0
  have hv : V ∈ axes p := by
    refine ⟨i,j,fun k l hh => ?_⟩
    simp only [V,Matrix.of_apply,if_neg (show ¬(k=i ∧ l=j) by tauto)]
  have hb : BddBelow ((fun W => fro (E - W)) '' axes p) := by
    refine ⟨0,?_⟩
    rintro x ⟨w,_,rfl⟩
    exact Real.sqrt_nonneg _
  apply (csInf_le hb (Set.mem_image_of_mem (fun W => fro (E - W)) hv)).trans
  apply fro_bound hm
  intro k l
  by_cases he : k=i ∧ l=j
  · simpa [V,he] using hm
  · simpa [V,he] using h k l (by tauto)

private theorem minor_bound {a b x y u v δ q : ℝ} (hq : 1 ≤ q) (hd : 0 ≤ δ)
    (hdx : |a-x| ≤ δ) (hdy : |b-y| ≤ δ)
    (hb : |b| ≤ |a|) (hmin : x*y = u*v)
    (hu : |u| ≤ δ) (hv : |v| ≤ q*|a| + δ) :
    |b| ≤ (q+4)*δ := by
  by_cases he : |a| ≤ δ
  · exact hb.trans (he.trans (by nlinarith))
  have hp : 0 < |a| := hd.trans_lt (lt_of_not_ge he)
  have hx : |x| ≤ |a|+δ := by
    have h := abs_sub_le x a 0
    rw [sub_zero,sub_zero,abs_sub_comm x a] at h
    linarith
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = |a*b| := (abs_mul a b).symm
    _ = |(a-x)*b + x*(b-y) + u*v| := by congr 1; linear_combination hmin
    _ ≤ |(a-x)*b| + |x*(b-y)| + |u*v| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ δ*|a| + (|a|+δ)*δ + δ*(q*|a|+δ) := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul hdx hb (abs_nonneg _) hd)
        (mul_le_mul hx hdy (abs_nonneg _) (by positivity)))
        (mul_le_mul hu hv (abs_nonneg _) hd)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge he) hd]

private theorem diagonal_bound {E : Table p} {D : ℝ} (hm : ∀ i j, |E i j| ≤ D)
    (i : Inputs p) : |slice E i i| ≤ p*D := by
  have hl (f : Fin p → ℝ) (hf : ∀ i, |f i| ≤ D) : |∑ i, f i| ≤ p*D :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => hf i)).trans_eq (by simp))
  cases i with
  | inl i => simpa [slice] using hl (E i) (hm i)
  | inr j => simpa [slice] using hl (fun i => E i j) (fun i => hm i j)

theorem tail_pivot {E : Table p} {B : Matrix (Inputs p) (Inputs p) ℝ} {δ : ℝ}
    (hd : 0 ≤ δ)
    (hB : ∀ i j k l, B i j * B k l = B i l * B k j)
    (hδ : ∀ i j, |slice E i j - B i j| ≤ δ)
    (i j : Fin p) (hp : ∀ k l, |E k l| ≤ |E i j|) :
    ∀ k l, k ≠ i ∨ l ≠ j → |E k l| ≤ ((p:ℝ)+4)*δ := by
  have hq : (1:ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt i.isLt))
  have hub (s t : Inputs p) : |B s t| ≤ |slice E s t| + δ := by
    have h := abs_sub_le (B s t) (slice E s t) 0
    rw [sub_zero,sub_zero,abs_sub_comm (B s t)] at h
    linarith [hδ s t]
  have hv (s t : Inputs p) (hc : |slice E s t| ≤ p*|E i j|) :
      |B s t| ≤ (p:ℝ)*|E i j| + δ := (hub s t).trans (add_le_add_left hc _)
  intro k l h
  have hm := hB (.inl i) (.inr j) (.inr l) (.inl k)
  have hz (w : Inputs p) : |B w w| ≤ (p:ℝ)*|E i j| + δ := hv _ _ (diagonal_bound hp w)
  by_cases hk : k = i
  · subst k
    have hl : l ≠ j := h.resolve_left (not_not_intro rfl)
    rw [mul_comm (B (.inl i) (.inl i))] at hm
    exact minor_bound hq hd (hδ (.inl i) (.inr j)) (hδ (.inr l) (.inl i))
      (hp i l) hm (by simpa [slice,diagonal_apply,hl] using hub (.inr l) (.inr j)) (hz _)
  · refine minor_bound hq hd (hδ (.inl i) (.inr j)) (hδ (.inr l) (.inl k))
      (hp k l) hm (by simpa [slice,diagonal_apply,Ne.symm hk] using hub (.inl i) (.inl k)) ?_
    apply hv
    by_cases he : l=j
    · subst l; exact diagonal_bound hp _
    · simp [slice,he]; positivity

theorem inputs_size (hp : 0 < p) : 2 ≤ Fintype.card (Inputs p) := by
  simpa only [Inputs, Fintype.card_sum, Fintype.card_fin] using
    (Nat.add_le_add (Nat.succ_le_of_lt hp) (Nat.succ_le_of_lt hp))

theorem inputs_at_zero {p : ℕ} (hp : 0 < p) : 0 < Fintype.card (Inputs p) :=
  lt_of_lt_of_le (Nat.zero_lt_succ 1) (inputs_size hp)

theorem inputs_at_one {p : ℕ} (hp : 0 < p) : 1 < Fintype.card (Inputs p) :=
  lt_of_lt_of_le (Nat.lt_succ_self 1) (inputs_size hp)


/-- Lemma 2. In fact oddness is unnecessary and the factor is explicit. -/
theorem singular_bounds (hp : 0 < p) (E : Table p) :
    fro E / p ≤ singular (slice E) ⟨0, inputs_at_zero hp⟩ ∧
    (1 / ((p:ℝ)*(p+4))) * axisDistance E ≤
      singular (slice E) ⟨1, inputs_at_one hp⟩ := by
  have hn := inputs_size hp
  have hm := symmetric E
  rw [singular_eq hm,singular_eq hm]
  obtain ⟨hmax,B,hB,hδ⟩ := rank_one_tail hm hn
  constructor
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < p),mul_comm]
    apply fro_bound (σ_nonneg _ _)
    intro i j
    exact hmax (.inl i) (.inr j)
  · haveI : NeZero p := ⟨hp.ne'⟩
    obtain ⟨⟨i,j⟩,_,hk⟩ := Finset.exists_max_image Finset.univ
      (fun z : Fin p × Fin p => |E z.1 z.2|) Finset.univ_nonempty
    have hpeak (k l : Fin p) : |E k l| ≤ |E i j| := hk (k,l) (Finset.mem_univ _)
    have hd := σ_nonneg hm ⟨1,by omega⟩
    have ha := tail_pivot hd hB hδ i j hpeak
    have hb := distance_bound (by positivity) i j ha
    rw [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < p*(p+4)),mul_assoc]
    exact hb

theorem lemma_two (hp : 0 < p) : ∃ b : ℝ, 0 < b ∧ ∀ E : Table p,
    fro E / p ≤ singular (slice E) ⟨0, inputs_at_zero hp⟩ ∧
    b * axisDistance E ≤ singular (slice E) ⟨1, inputs_at_one hp⟩ :=
  ⟨1/((p:ℝ)*(p+4)),by positivity,singular_bounds hp⟩

#print axioms lemma_two
#print axioms singular_bounds
#print axioms tail_pivot
end
end MAIS.O6
