module

public import StructureCompetition.MatrixPolynomial.ScalarBranches

/-!
# Sharp Degree Bound Construction (§3 of MATRIX-POLYNOMIAL.md)

Proves that for every `r ≥ 1` (odd degree `D = 2 * r - 1`), there exists an
`OddPosLeadPoly` `P` with `P.p.natDegree = 2 * r - 1` and `P.tau = r`, attaining
equality in the degree bound
`Nat.choose (n + P.tau - 1) n = Nat.choose (n + (D - 1) / 2) n`.

Also establishes the open branch ranges `openRange P k = P.p.eval '' P.openInterval k`
and continuous scalar local inverses `invBranch P k` needed for the matrix open-locus
and component characterization.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Polynomial Set Filter Topology Finset


private lemma mvt_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) := by
  let s := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x => f x - s * x
  have hgc : ContinuousOn g (Set.Icc a b) :=
    hfc.sub (continuousOn_const.mul continuousOn_id)
  have hgab : g a = g b := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    simp only [g, s]
    field_simp [hne]
    ring
  have hgd : ∀ x ∈ Set.Ioo a b, HasDerivAt g (f' x - s) x := fun x hx => by
    have hlin : HasDerivAt (fun t : ℝ => s * t) s x := by
      have h := (C s * X : ℝ[X]).hasDerivAt x
      simpa only [eval_mul, eval_C, eval_X, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one] using h
    exact (hfd x hx).sub hlin
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab hgc hgab hgd
  exact ⟨c, hc, sub_eq_zero.mp h0⟩

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-! ### Formal Polynomial Antiderivative -/

/-- Formal antiderivative of a real polynomial with constant term `0`. -/
noncomputable def polyIntegral (q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)

lemma derivative_polyIntegral (q : ℝ[X]) : (polyIntegral q).derivative = q := by
  unfold polyIntegral
  rw [Polynomial.derivative_sum]
  have hterm : ∀ k ∈ Finset.range (q.natDegree + 1),
      (C (q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)).derivative = C (q.coeff k) * X ^ k := by
    intro k _
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, ← mul_assoc, ← Polynomial.C_mul]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, div_mul_cancel₀ _ hne, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_range_C_mul_X_pow q).symm

lemma polyIntegral_natDegree {q : ℝ[X]} (hq : q ≠ 0) :
    (polyIntegral q).natDegree = q.natDegree + 1 := by
  have hderiv : (polyIntegral q).derivative = q := derivative_polyIntegral q
  have hle : (polyIntegral q).natDegree ≤ q.natDegree + 1 := by
    unfold polyIntegral
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hk' : k ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (C (q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)).natDegree
        ≤ (C (q.coeff k / ((k : ℝ) + 1))).natDegree + (X ^ (k + 1) : ℝ[X]).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (k + 1) := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ q.natDegree + 1 := by omega
  have hge : q.natDegree ≤ (polyIntegral q).natDegree - 1 := by
    have h1 := Polynomial.natDegree_derivative_le (polyIntegral q)
    rwa [hderiv] at h1
  have hpos : 0 < (polyIntegral q).natDegree := by
    by_contra h0
    have h0' : (polyIntegral q).natDegree = 0 := by omega
    have hd0 : (polyIntegral q).derivative = 0 := Polynomial.derivative_eq_zero.mpr h0'
    rw [hderiv] at hd0
    exact hq hd0
  omega

lemma polyIntegral_leadingCoeff {q : ℝ[X]} (hq : q ≠ 0) :
    (polyIntegral q).leadingCoeff = q.leadingCoeff / ((q.natDegree : ℝ) + 1) := by
  have hdeg := polyIntegral_natDegree hq
  have hderiv := derivative_polyIntegral q
  have hcoeff : ((polyIntegral q).derivative).coeff q.natDegree =
      (polyIntegral q).coeff (q.natDegree + 1) * ((q.natDegree : ℝ) + 1) := by
    rw [Polynomial.coeff_derivative]
  rw [hderiv] at hcoeff
  have hne : ((q.natDegree : ℝ) + 1) ≠ 0 := by positivity
  rw [Polynomial.leadingCoeff, hdeg, Polynomial.leadingCoeff]
  exact eq_div_of_mul_eq hne hcoeff.symm

/-! ### Sharpness Construction (§3): `p_ε'(t) = ∏_{i=1}^{r-1} ((t - i)^2 - ε^2)` -/

/-- Derivative polynomial `q_ε(t) = ∏_{i ∈ range (r - 1)} ((t - (i + 1))^2 - ε^2)`. -/
noncomputable def sharpDerivPoly (r : ℕ) (ε : ℝ) : ℝ[X] :=
  ∏ i ∈ Finset.range (r - 1), ((X - C ((i : ℝ) + 1)) ^ 2 - C (ε ^ 2))

private lemma factor_monic (c ε : ℝ) : ((X - C c) ^ 2 - C (ε ^ 2) : ℝ[X]).Monic := by
  have h1 : ((X - C c) ^ 2 : ℝ[X]).Monic := (Polynomial.monic_X_sub_C c).pow 2
  have hdeg1 : ((X - C c) ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hdeg_lt : (C (ε ^ 2) : ℝ[X]).degree < ((X - C c) ^ 2 : ℝ[X]).degree := by
    rw [Polynomial.degree_eq_natDegree h1.ne_zero, hdeg1]
    exact (Polynomial.degree_C_le).trans_lt (by norm_num)
  rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt]
  exact h1

private lemma factor_natDegree (c ε : ℝ) :
    ((X - C c) ^ 2 - C (ε ^ 2) : ℝ[X]).natDegree = 2 := by
  have h1 : ((X - C c) ^ 2 : ℝ[X]).Monic := (Polynomial.monic_X_sub_C c).pow 2
  have hdeg1 : ((X - C c) ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hlt : (C (ε ^ 2) : ℝ[X]).natDegree < ((X - C c) ^ 2 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_C, hdeg1]; omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg1]

lemma sharpDerivPoly_monic (r : ℕ) (ε : ℝ) : (sharpDerivPoly r ε).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => factor_monic _ _

lemma sharpDerivPoly_natDegree (r : ℕ) (ε : ℝ) :
    (sharpDerivPoly r ε).natDegree = 2 * (r - 1) := by
  unfold sharpDerivPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => factor_monic _ _]
  have hterm : ∀ i ∈ Finset.range (r - 1),
      (((X - C ((i : ℝ) + 1)) ^ 2 - C (ε ^ 2) : ℝ[X]).natDegree) = 2 := fun _ _ => factor_natDegree _ _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

lemma sharpDerivPoly_eval (r : ℕ) (ε t : ℝ) :
    (sharpDerivPoly r ε).eval t = ∏ i ∈ Finset.range (r - 1), ((t - ((i : ℝ) + 1)) ^ 2 - ε ^ 2) := by
  unfold sharpDerivPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => by simp

/-- The extremal polynomial `p_ε` of odd degree `2 * r - 1`. -/
noncomputable def sharpPoly (r : ℕ) (_hr : 1 ≤ r) (ε : ℝ) : OddPosLeadPoly where
  p := polyIntegral (sharpDerivPoly r ε)
  odd_deg := by
    rw [polyIntegral_natDegree (sharpDerivPoly_monic r ε).ne_zero, sharpDerivPoly_natDegree]
    exact ⟨r - 1, by omega⟩
  pos_lead := by
    rw [polyIntegral_leadingCoeff (sharpDerivPoly_monic r ε).ne_zero,
      (sharpDerivPoly_monic r ε).leadingCoeff]
    positivity

lemma sharpPoly_natDegree (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) :
    (sharpPoly r hr ε).p.natDegree = 2 * r - 1 := by
  change (polyIntegral (sharpDerivPoly r ε)).natDegree = 2 * r - 1
  rw [polyIntegral_natDegree (sharpDerivPoly_monic r ε).ne_zero, sharpDerivPoly_natDegree]
  omega

/-- For `ε = 0`, `p_0` is strictly increasing on `ℝ`. -/
lemma sharpPoly_zero_strictMono (r : ℕ) (hr : 1 ≤ r) :
    StrictMono (sharpPoly r hr 0).p.eval := by
  have hderiv : ∀ t : ℝ, HasDerivAt (sharpPoly r hr 0).p.eval ((sharpDerivPoly r 0).eval t) t := by
    intro t
    have h : HasDerivAt (polyIntegral (sharpDerivPoly r 0)).eval
        ((polyIntegral (sharpDerivPoly r 0)).derivative.eval t) t :=
      (polyIntegral (sharpDerivPoly r 0)).hasDerivAt t
    rwa [derivative_polyIntegral] at h
  have hnonneg : ∀ t : ℝ, 0 ≤ (sharpDerivPoly r 0).eval t := by
    intro t
    rw [sharpDerivPoly_eval]
    exact Finset.prod_nonneg fun i _ => by simp [sq_nonneg]
  have hmono : Monotone (sharpPoly r hr 0).p.eval := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, _, hc⟩ := mvt_hasDerivAt hlt (sharpPoly r hr 0).p.continuous.continuousOn
        (fun t _ => hderiv t)
      have h0 := hnonneg c
      rw [hc] at h0
      have hba : 0 < b - a := sub_pos.mpr hlt
      exact sub_nonneg.mp ((div_nonneg_iff.mp h0).elim (fun h => h.1)
        (fun h => absurd hba (not_lt_of_ge h.2)))
  -- Strictly monotone because q_0 has only finitely many roots, so p_0 cannot be constant on [a, b]!
  intro a b hab
  have hle : (sharpPoly r hr 0).p.eval a ≤ (sharpPoly r hr 0).p.eval b := hmono (le_of_lt hab)
  refine lt_of_le_of_ne hle ?_
  intro heq
  -- If p_0(a) = p_0(b), then p_0 is constant on [a, b], so its derivative q_0 vanishes on (a, b),
  -- contradicting finiteness of roots of q_0 ≠ 0!
  have hconst : ∀ t ∈ Set.Ioo a b, (sharpDerivPoly r 0).eval t = 0 := by
    intro t ht
    have hloc : IsLocalMax (sharpPoly r hr 0).p.eval t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      have h1 : (sharpPoly r hr 0).p.eval x ≤ (sharpPoly r hr 0).p.eval b := hmono (le_of_lt hx.2)
      have h2 : (sharpPoly r hr 0).p.eval a ≤ (sharpPoly r hr 0).p.eval t := hmono (le_of_lt ht.1)
      linarith
    exact hloc.hasDerivAt_eq_zero (hderiv t)
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  have hsub : Set.Ioo a b ⊆ ((sharpDerivPoly r 0).roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sharpDerivPoly_monic r 0).ne_zero]
    exact hconst t ht
  exact hinf ((Finset.finite_toSet _).subset hsub)

/-- Continuity of `(ε, x) ↦ (sharpPoly r hr ε).p.eval x`. -/
lemma continuous_sharpPoly_eval (r : ℕ) (hr : 1 ≤ r) :
    Continuous (fun p : ℝ × ℝ => (sharpPoly r hr p.1).p.eval p.2) := by
  -- Expand polyIntegral explicitly: coefficients are polynomials in ε!
  -- Even simpler: (sharpPoly r hr ε).p.eval x = ∑ k ∈ range (2*(r-1) + 1), (coeff k of sharpDerivPoly r ε) / (k+1) * x^(k+1),
  -- and each coeff k of sharpDerivPoly r ε is continuous in ε.
  have hcoeff_cont : ∀ k : ℕ, Continuous (fun ε : ℝ => (sharpDerivPoly r ε).coeff k) := by
    -- By induction on Finset s, every coeff k of ∏ i ∈ s, ((X - C (i+1))^2 - C (ε^2)) is continuous in ε!
    have hprod_cont : ∀ (s : Finset ℕ) (k : ℕ),
        Continuous (fun ε : ℝ => (∏ i ∈ s, ((X - C ((i : ℝ) + 1)) ^ 2 - C (ε ^ 2) : ℝ[X])).coeff k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro k; simp only [Finset.prod_empty]; exact continuous_const
      | insert a s ha ih =>
        intro k
        simp only [Finset.prod_insert ha, Polynomial.coeff_mul]
        refine continuous_sum_finset _ _ fun p _ => Continuous.mul ?_ (ih p.2)
        -- coeff p.1 of ((X - C (a+1))^2 - C (ε^2)) is continuous in ε
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C]
        refine continuous_const.sub ?_
        split_ifs
        · exact continuous_pow 2
        · exact continuous_const
    exact hprod_cont (Finset.range (r - 1))
  have heq : (fun p : ℝ × ℝ => (sharpPoly r hr p.1).p.eval p.2) =
      fun p => ∑ k ∈ Finset.range (2 * (r - 1) + 1),
        ((sharpDerivPoly r p.1).coeff k / ((k : ℝ) + 1)) * p.2 ^ (k + 1) := by
    ext ⟨ε, x⟩
    change (polyIntegral (sharpDerivPoly r ε)).eval x = _
    unfold polyIntegral
    rw [sharpDerivPoly_natDegree]
    change (Polynomial.evalRingHom x) (∑ k ∈ Finset.range (2 * (r - 1) + 1),
      C ((sharpDerivPoly r ε).coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [heq]
  refine continuous_sum_finset _ _ fun k _ => ?_
  exact (((hcoeff_cont k).comp continuous_fst).div_const _).mul
    ((continuous_pow (k + 1)).comp continuous_snd)

/-- For `0 < ε < 1 / 4`, the local extrema of `sharpPoly r hr ε` are precisely
`{ (i + 1) - ε, (i + 1) + ε | i < r - 1 }`, in strictly increasing order! -/
lemma sharpPoly_extrFinset (r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (sharpPoly r hr ε).extrFinset =
      (Finset.range (r - 1)).biUnion fun i => {((i : ℝ) + 1) - ε, ((i : ℝ) + 1) + ε} := by
  have hderiv : ∀ t : ℝ, HasDerivAt (sharpPoly r hr ε).p.eval ((sharpDerivPoly r ε).eval t) t := by
    intro t
    have h : HasDerivAt (polyIntegral (sharpDerivPoly r ε)).eval
        ((polyIntegral (sharpDerivPoly r ε)).derivative.eval t) t :=
      (polyIntegral (sharpDerivPoly r ε)).hasDerivAt t
    rwa [derivative_polyIntegral] at h
  ext c
  simp only [OddPosLeadPoly.mem_extrFinset, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hc
    have hd0 : (sharpDerivPoly r ε).eval c = 0 := hc.hasDerivAt_eq_zero (hderiv c)
    rw [sharpDerivPoly_eval, Finset.prod_eq_zero_iff] at hd0
    obtain ⟨i, hi, hfac⟩ := hd0
    rw [Finset.mem_range] at hi
    have hsq : (c - ((i : ℝ) + 1)) ^ 2 = ε ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨i, hi, Or.inr (by linarith)⟩
    · exact ⟨i, hi, Or.inl (by linarith)⟩
  · -- Conversely, every (i + 1) - ε and (i + 1) + ε is a simple root of q_ε, hence a local extremum!
    rintro ⟨i, hi, hc | hc⟩
    · -- c = (i + 1) - ε: q_ε changes sign from + to - (or - to +) across c
      subst hc
      -- On (c - ε/2, c) and (c, c + ε/2), every factor j ≠ i has strictly positive sign,
      -- while factor i = (t - (i+1))^2 - ε^2 is > 0 for t < (i+1) - ε and < 0 for (i+1) - ε < t < (i+1) + ε!
      have hpos_other : ∀ j ∈ Finset.range (r - 1), j ≠ i →
          ∀ t ∈ Set.Ioo (((i : ℝ) + 1) - ε - ε / 2) (((i : ℝ) + 1) - ε + ε / 2),
          0 < (t - ((j : ℝ) + 1)) ^ 2 - ε ^ 2 := by
        intro j _ hji t ht
        have hdist : 1 ≤ |((i : ℝ) + 1) - ((j : ℝ) + 1)| := by
          have : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast hji.symm
          have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr this)
          have h2 : (1 : ℝ) ≤ |((i : ℝ) - (j : ℝ))| := by
            have h3 : (1 : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
            simpa using h3
          simpa [add_sub_add_right_eq_sub] using h2
        have ht_close : |t - ((i : ℝ) + 1)| < 2 * ε := by
          rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
        have hgt : ε < |t - ((j : ℝ) + 1)| := by
          have htri := abs_sub_abs_le_abs_sub (((i : ℝ) + 1) - ((j : ℝ) + 1)) (((i : ℝ) + 1) - t)
          have heq : (((i : ℝ) + 1) - ((j : ℝ) + 1)) - (((i : ℝ) + 1) - t) = t - ((j : ℝ) + 1) := by ring
          rw [heq, abs_sub_comm ((i : ℝ) + 1) t] at htri
          linarith
        have hsq : ε ^ 2 < |t - ((j : ℝ) + 1)| ^ 2 := sq_lt_sq' (by linarith) hgt
        rw [sq_abs] at hsq
        linarith
      -- Therefore q_ε(t) > 0 on (c - ε/2, c) and q_ε(t) < 0 on (c, c + ε/2), so c is a local max!
      refine Or.inr ?_
      filter_upwards [isOpen_Ioo.mem_nhds (show ((i : ℝ) + 1) - ε ∈
          Set.Ioo (((i : ℝ) + 1) - ε - ε / 2) (((i : ℝ) + 1) - ε + ε / 2) by
          exact ⟨by linarith, by linarith⟩)] with x hx
      -- Use MVT between x and c = (i + 1) - ε!
      by_cases hxc : x = ((i : ℝ) + 1) - ε
      · rw [hxc]
      · rcases lt_or_gt_of_ne hxc with hlt | hgt
        · obtain ⟨ξ, hξ, hmvt⟩ := mvt_hasDerivAt hlt
            (sharpPoly r hr ε).p.continuous.continuousOn
            (fun t _ => hderiv t)
          have hξ_in : ξ ∈ Set.Ioo (((i : ℝ) + 1) - ε - ε / 2) (((i : ℝ) + 1) - ε + ε / 2) :=
            ⟨lt_trans hx.1 hξ.1, lt_trans hξ.2 (by linarith)⟩
          have hq_pos : 0 < (sharpDerivPoly r ε).eval ξ := by
            rw [sharpDerivPoly_eval]
            refine Finset.prod_pos fun j hj => ?_
            by_cases hji : j = i
            · subst hji
              have h1 : (ξ - ((j : ℝ) + 1)) < -ε := by linarith [hξ.2]
              nlinarith
            · exact hpos_other j hj hji ξ hξ_in
          have hsub : 0 < ((i : ℝ) + 1) - ε - x := by linarith
          have hnum : 0 < (sharpPoly r hr ε).p.eval (((i : ℝ) + 1) - ε) - (sharpPoly r hr ε).p.eval x := by
            rw [hmvt] at hq_pos
            exact (div_pos_iff_of_pos_right hsub).mp hq_pos
          linarith
        · obtain ⟨ξ, hξ, hmvt⟩ := mvt_hasDerivAt hgt
            (sharpPoly r hr ε).p.continuous.continuousOn
            (fun t _ => hderiv t)
          have hξ_in : ξ ∈ Set.Ioo (((i : ℝ) + 1) - ε - ε / 2) (((i : ℝ) + 1) - ε + ε / 2) :=
            ⟨lt_trans (by linarith) hξ.1, lt_trans hξ.2 hx.2⟩
          have hq_neg : (sharpDerivPoly r ε).eval ξ < 0 := by
            rw [sharpDerivPoly_eval, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)]
            have hfac_neg : (ξ - ((i : ℝ) + 1)) ^ 2 - ε ^ 2 < 0 := by
              have h1 : -ε < ξ - ((i : ℝ) + 1) := by linarith [hξ.1]
              have h2 : ξ - ((i : ℝ) + 1) < ε := by linarith [hξ_in.2]
              nlinarith
            have hrest_pos : 0 < ∏ j ∈ (Finset.range (r - 1)).erase i, ((ξ - ((j : ℝ) + 1)) ^ 2 - ε ^ 2) :=
              Finset.prod_pos fun j hj =>
                hpos_other j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) ξ hξ_in
            exact mul_neg_of_neg_of_pos hfac_neg hrest_pos
          have hsub : 0 < x - (((i : ℝ) + 1) - ε) := by linarith
          have hnum : (sharpPoly r hr ε).p.eval x - (sharpPoly r hr ε).p.eval (((i : ℝ) + 1) - ε) < 0 := by
            rw [hmvt] at hq_neg
            exact (div_neg_iff.mp hq_neg).elim (fun h => absurd hsub (not_lt_of_gt h.2)) (fun h => h.1)
          linarith
    · -- c = (i + 1) + ε: local minimum by identical MVT argument!
      subst hc
      have hpos_other : ∀ j ∈ Finset.range (r - 1), j ≠ i →
          ∀ t ∈ Set.Ioo (((i : ℝ) + 1) + ε - ε / 2) (((i : ℝ) + 1) + ε + ε / 2),
          0 < (t - ((j : ℝ) + 1)) ^ 2 - ε ^ 2 := by
        intro j _ hji t ht
        have hdist : 1 ≤ |((i : ℝ) + 1) - ((j : ℝ) + 1)| := by
          have : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast hji.symm
          have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr this)
          have h2 : (1 : ℝ) ≤ |((i : ℝ) - (j : ℝ))| := by
            have h3 : (1 : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
            simpa using h3
          simpa [add_sub_add_right_eq_sub] using h2
        have ht_close : |t - ((i : ℝ) + 1)| < 2 * ε := by
          rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
        have hgt : ε < |t - ((j : ℝ) + 1)| := by
          have htri := abs_sub_abs_le_abs_sub (((i : ℝ) + 1) - ((j : ℝ) + 1)) (((i : ℝ) + 1) - t)
          have heq : (((i : ℝ) + 1) - ((j : ℝ) + 1)) - (((i : ℝ) + 1) - t) = t - ((j : ℝ) + 1) := by ring
          rw [heq, abs_sub_comm ((i : ℝ) + 1) t] at htri
          linarith
        have hsq : ε ^ 2 < |t - ((j : ℝ) + 1)| ^ 2 := sq_lt_sq' (by linarith) hgt
        rw [sq_abs] at hsq
        linarith
      refine Or.inl ?_
      filter_upwards [isOpen_Ioo.mem_nhds (show ((i : ℝ) + 1) + ε ∈
          Set.Ioo (((i : ℝ) + 1) + ε - ε / 2) (((i : ℝ) + 1) + ε + ε / 2) by
          exact ⟨by linarith, by linarith⟩)] with x hx
      by_cases hxc : x = ((i : ℝ) + 1) + ε
      · rw [hxc]
      · rcases lt_or_gt_of_ne hxc with hlt | hgt
        · obtain ⟨ξ, hξ, hmvt⟩ := mvt_hasDerivAt hlt
            (sharpPoly r hr ε).p.continuous.continuousOn
            (fun t _ => hderiv t)
          have hξ_in : ξ ∈ Set.Ioo (((i : ℝ) + 1) + ε - ε / 2) (((i : ℝ) + 1) + ε + ε / 2) :=
            ⟨lt_trans hx.1 hξ.1, lt_trans hξ.2 (by linarith)⟩
          have hq_neg : (sharpDerivPoly r ε).eval ξ < 0 := by
            rw [sharpDerivPoly_eval, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)]
            have hfac_neg : (ξ - ((i : ℝ) + 1)) ^ 2 - ε ^ 2 < 0 := by
              have h1 : -ε < ξ - ((i : ℝ) + 1) := by linarith [hξ_in.1]
              have h2 : ξ - ((i : ℝ) + 1) < ε := by linarith [hξ.2]
              nlinarith
            have hrest_pos : 0 < ∏ j ∈ (Finset.range (r - 1)).erase i, ((ξ - ((j : ℝ) + 1)) ^ 2 - ε ^ 2) :=
              Finset.prod_pos fun j hj =>
                hpos_other j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) ξ hξ_in
            exact mul_neg_of_neg_of_pos hfac_neg hrest_pos
          have hsub : 0 < ((i : ℝ) + 1) + ε - x := by linarith
          have hnum : (sharpPoly r hr ε).p.eval (((i : ℝ) + 1) + ε) - (sharpPoly r hr ε).p.eval x < 0 := by
            rw [hmvt] at hq_neg
            exact (div_neg_iff.mp hq_neg).elim (fun h => absurd hsub (not_lt_of_gt h.2)) (fun h => h.1)
          linarith
        · obtain ⟨ξ, hξ, hmvt⟩ := mvt_hasDerivAt hgt
            (sharpPoly r hr ε).p.continuous.continuousOn
            (fun t _ => hderiv t)
          have hξ_in : ξ ∈ Set.Ioo (((i : ℝ) + 1) + ε - ε / 2) (((i : ℝ) + 1) + ε + ε / 2) :=
            ⟨lt_trans (by linarith) hξ.1, lt_trans hξ.2 hx.2⟩
          have hq_pos : 0 < (sharpDerivPoly r ε).eval ξ := by
            rw [sharpDerivPoly_eval]
            refine Finset.prod_pos fun j hj => ?_
            by_cases hji : j = i
            · subst hji
              have h1 : ε < ξ - ((j : ℝ) + 1) := by linarith [hξ.1]
              nlinarith
            · exact hpos_other j hj hji ξ hξ_in
          have hsub : 0 < x - (((i : ℝ) + 1) + ε) := by linarith
          have hnum : 0 < (sharpPoly r hr ε).p.eval x - (sharpPoly r hr ε).p.eval (((i : ℝ) + 1) + ε) := by
            rw [hmvt] at hq_pos
            exact (div_pos_iff_of_pos_right hsub).mp hq_pos
          linarith

/-- The prescribed primitive achieves the maximal number of intervals
for *every* sufficiently small positive parameter. -/
theorem sharpPoly_small (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (sharpPoly r hr ε).tau = r := by
  by_cases hr1 : r = 1
  · subst hr1
    apply Eventually.of_forall
    intro ε
    have hle := (sharpPoly 1 le_rfl ε).tau_le_half_deg_succ
    rw [sharpPoly_natDegree] at hle
    have hge := (sharpPoly 1 le_rfl ε).tau_pos
    omega
  · -- r ≥ 2: pick witness values z_j = p_0(j + 1/2) for j : Fin r
    let z : Fin r → ℝ := fun j => (sharpPoly r hr 0).p.eval ((j.1 : ℝ) + 1 / 2)
    have hmono0 := sharpPoly_zero_strictMono r hr
    -- For each i : Fin (r - 1), p_0(i + 1) lies strictly between z_i and z_{i+1}!
    have hgap : ∀ i : Fin (r - 1),
        z ⟨i.1, by omega⟩ < (sharpPoly r hr 0).p.eval ((i.1 : ℝ) + 1) ∧
        (sharpPoly r hr 0).p.eval ((i.1 : ℝ) + 1) < z ⟨i.1 + 1, by omega⟩ := by
      intro i
      constructor
      · exact hmono0 (by dsimp; linarith)
      · exact hmono0 (by dsimp; push_cast; linarith)
    -- By continuity of (ε, x) ↦ p_ε(x) at (0, i + 1), there is ε ∈ (0, 1/4) such that
    -- for all i < r - 1, both p_ε(i + 1 - ε) and p_ε(i + 1 + ε) lie in (z_i, z_{i+1})!
    have hε_ex : ∀ᶠ ε in 𝓝 (0 : ℝ),
        ∀ i : Fin (r - 1),
          z ⟨i.1, by omega⟩ < (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε) ∧
          (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε) < z ⟨i.1 + 1, by omega⟩ ∧
          z ⟨i.1, by omega⟩ < (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε) ∧
          (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε) < z ⟨i.1 + 1, by omega⟩ := by
      have hev_i : ∀ i : Fin (r - 1), ∀ᶠ ε in 𝓝 (0 : ℝ),
          z ⟨i.1, by omega⟩ < (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε) ∧
          (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε) < z ⟨i.1 + 1, by omega⟩ ∧
          z ⟨i.1, by omega⟩ < (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε) ∧
          (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε) < z ⟨i.1 + 1, by omega⟩ := by
        intro i
        have hcL : Continuous (fun ε : ℝ => (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε)) :=
          (continuous_sharpPoly_eval r hr).comp (continuous_id.prodMk (continuous_const.sub continuous_id))
        have hcR : Continuous (fun ε : ℝ => (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε)) :=
          (continuous_sharpPoly_eval r hr).comp (continuous_id.prodMk (continuous_const.add continuous_id))
        have hg := hgap i
        have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), z ⟨i.1, by omega⟩ < (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε) :=
          hcL.continuousAt.eventually (Ioi_mem_nhds (by simpa using hg.1))
        have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε) < z ⟨i.1 + 1, by omega⟩ :=
          hcL.continuousAt.eventually (Iio_mem_nhds (by simpa using hg.2))
        have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), z ⟨i.1, by omega⟩ < (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε) :=
          hcR.continuousAt.eventually (Ioi_mem_nhds (by simpa using hg.1))
        have h4 : ∀ᶠ ε in 𝓝 (0 : ℝ), (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε) < z ⟨i.1 + 1, by omega⟩ :=
          hcR.continuousAt.eventually (Iio_mem_nhds (by simpa using hg.2))
        exact h1.and (h2.and (h3.and h4))
      have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin (r - 1),
          z ⟨i.1, by omega⟩ < (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε) ∧
          (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) - ε) < z ⟨i.1 + 1, by omega⟩ ∧
          z ⟨i.1, by omega⟩ < (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε) ∧
          (sharpPoly r hr ε).p.eval (((i.1 : ℝ) + 1) + ε) < z ⟨i.1 + 1, by omega⟩ :=
        Filter.eventually_all.mpr hev_i
      exact hall
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 4 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall, hε_ex.filter_mono nhdsWithin_le_nhds]
      with ε hε0 hε4 hε_bounds
    change 0 < ε at hε0
    let P := sharpPoly r hr ε
    change P.tau = r
    have hle : P.tau ≤ r := by
      have h := P.tau_le_half_deg_succ
      rw [sharpPoly_natDegree] at h
      omega
    -- Identify the sorted extrema of P explicitly: extrPt ⟨2*i, _⟩ = (i+1) - ε and extrPt ⟨2*i+1, _⟩ = (i+1) + ε!
    let eFun : Fin (2 * (r - 1)) → ℝ := fun idx =>
      if Even idx.1 then ((idx.1 / 2 : ℕ) : ℝ) + 1 - ε else ((idx.1 / 2 : ℕ) : ℝ) + 1 + ε
    have heFun_strict : StrictMono eFun := by
      intro a b hab
      simp only [eFun]
      by_cases hdiv : a.1 / 2 = b.1 / 2
      · -- Then a is even and b = a + 1 is odd!
        have hae : Even a.1 := by
          have : a.1 < b.1 := hab
          exact ⟨a.1 / 2, by omega⟩
        have hbo : ¬ Even b.1 := by
          have : a.1 < b.1 := hab
          intro ⟨m, hm⟩; omega
        rw [ite_eq_left hae, ite_eq_right hbo, hdiv]
        linarith
      · have hlt_div : a.1 / 2 + 1 ≤ b.1 / 2 := by
          have : a.1 < b.1 := hab
          omega
        have hcast : ((a.1 / 2 : ℕ) : ℝ) + 1 ≤ ((b.1 / 2 : ℕ) : ℝ) := by exact_mod_cast hlt_div
        split_ifs <;> linarith
    have heFun_range : Finset.univ.image eFun = P.extrFinset := by
      rw [sharpPoly_extrFinset r hr hε0 hε4]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨idx, rfl⟩
        refine ⟨idx.1 / 2, by have := idx.2; omega, ?_⟩
        simp only [eFun]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro ⟨i, hi, rfl | rfl⟩
        · refine ⟨⟨2 * i, by omega⟩, ?_⟩
          have hev : Even (2 * i) := ⟨i, by omega⟩
          change (if Even (2 * i) then ((2 * i / 2 : ℕ) : ℝ) + 1 - ε else ((2 * i / 2 : ℕ) : ℝ) + 1 + ε) = _
          rw [ite_eq_left hev]
          have : 2 * i / 2 = i := by omega
          rw [this]
        · refine ⟨⟨2 * i + 1, by omega⟩, ?_⟩
          have hodd : ¬ Even (2 * i + 1) := by intro ⟨m, hm⟩; omega
          simp only [eFun, ite_eq_right hodd]
          have : (2 * i + 1) / 2 = i := by omega
          rw [this]
    have hnum : P.numExtr = 2 * (r - 1) := by
      unfold OddPosLeadPoly.numExtr
      rw [← heFun_range, Finset.card_image_of_injective _ heFun_strict.injective, Finset.card_fin]
    have hextr_eq : ∀ j : Fin P.numExtr, P.extrPt j = eFun (j.cast hnum) := by
      let emb : Fin P.numExtr ↪o ℝ :=
        OrderEmbedding.ofStrictMono (fun j => eFun (j.cast hnum))
          (fun a b hab => heFun_strict (by simpa using hab))
      have heq : emb = P.extrPt :=
        Finset.orderEmbOfFin_unique' rfl (f := emb) fun j => by
          change eFun (j.cast hnum) ∈ P.extrFinset
          rw [← heFun_range]
          exact Finset.mem_image_of_mem eFun (Finset.mem_univ _)
      intro j
      exact (congrFun (congrArg DFunLike.coe heq) j).symm
    -- Now prove that for every extremal point j : Fin P.numExtr, p(extrPt j) ∈ (z_{j/2}, z_{j/2 + 1})!
    have hextr_val : ∀ j : Fin P.numExtr,
        z ⟨j.1 / 2, by have := j.2; omega⟩ < P.p.eval (P.extrPt j) ∧
        P.p.eval (P.extrPt j) < z ⟨j.1 / 2 + 1, by have := j.2; omega⟩ := by
      intro j
      rw [hextr_eq j]
      have hj_div : j.1 / 2 < r - 1 := by have := j.2; omega
      have hb := hε_bounds ⟨j.1 / 2, hj_div⟩
      simp only [eFun, Fin.val_cast]
      split_ifs
      · exact ⟨hb.1, hb.2.1⟩
      · exact ⟨hb.2.2.1, hb.2.2.2⟩
    -- Prove witness separation: no single P.closedRange k contains two distinct z p, z q!
    have hz_strict : StrictMono z := fun a b hab => hmono0 (by
      have : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
      linarith)
    have hsep : ∀ k (p q : Fin r),
        z p ∈ (P.closedRange k).toSet → z q ∈ (P.closedRange k).toSet → p = q := by
      intro k p q hp hq
      by_contra hne
      wlog hpq : p < q generalizing p q
      · exact this q p hq hp (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hpq) (Ne.symm hne))
      have hpq_nat : p.1 + 1 ≤ q.1 := hpq
      -- Check the 3 cases of closedRange k:
      by_cases hk0 : k.1 = 0
      · -- k = 0: hi = p(extrPt 0) < z 1 ≤ z q, contradicting z q ≤ hi!
        have hhi := hq.2
        unfold OddPosLeadPoly.closedRange at hhi
        rw [dite_eq_left hk0, dite_eq_left (by omega : 0 < P.numExtr)] at hhi
        dsimp only at hhi
        rw [EReal.coe_le_coe_iff] at hhi
        have hv := (hextr_val ⟨0, by omega⟩).2
        have hzq : z ⟨1, by omega⟩ ≤ z q := hz_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · by_cases hk1 : k.1 < P.numExtr
        · -- 0 < k < 2*(r-1): lo = min(vL, vR), hi = max(vL, vR) where
          -- vL = p(extrPt (k-1)) ∈ (z_{(k-1)/2}, z_{(k-1)/2 + 1})
          -- vR = p(extrPt k)     ∈ (z_{k/2},     z_{k/2 + 1}).
          -- Notice (k-1)/2 ≤ k/2 and k/2 + 1 ≤ (k-1)/2 + 2, so:
          -- lo > z_{(k-1)/2} and hi < z_{k/2 + 1}!
          -- If k is odd, (k-1)/2 = k/2, so (lo, hi) ⊂ (z_{k/2}, z_{k/2 + 1}) contains NO z_t!
          -- If k is even, k/2 = (k-1)/2 + 1, so (lo, hi) ⊂ (z_{k/2 - 1}, z_{k/2 + 1}) contains at most ONE z_t (namely z_{k/2})!
          -- In both cases, p > (k-1)/2 and q < k/2 + 1, so p + 1 ≤ q implies (k-1)/2 + 2 ≤ k/2, impossible!
          have hlo := hp.1
          have hhi := hq.2
          unfold OddPosLeadPoly.closedRange at hlo hhi
          rw [dite_eq_right hk0, dite_eq_left hk1] at hlo hhi
          dsimp only at hlo hhi
          have hvL := hextr_val ⟨k.1 - 1, by omega⟩
          have hvR := hextr_val ⟨k.1, hk1⟩
          have hzL_le : z ⟨(k.1 - 1) / 2, by omega⟩ ≤ z ⟨k.1 / 2, by omega⟩ :=
            hz_strict.monotone (Fin.mk_le_mk.mpr (Nat.div_le_div_right (by omega)))
          have hzR_le : z ⟨(k.1 - 1) / 2 + 1, by omega⟩ ≤ z ⟨k.1 / 2 + 1, by omega⟩ :=
            hz_strict.monotone (Fin.mk_le_mk.mpr (by omega))
          have hlo_gt : z ⟨(k.1 - 1) / 2, by omega⟩ < z p := by
            have hmin : z ⟨(k.1 - 1) / 2, by omega⟩ <
                min (P.p.eval (P.extrPt ⟨k.1 - 1, by omega⟩)) (P.p.eval (P.extrPt ⟨k.1, hk1⟩)) :=
              lt_min hvL.1 (lt_of_le_of_lt hzL_le hvR.1)
            have hlo' : min (P.p.eval (P.extrPt ⟨k.1 - 1, by omega⟩))
                (P.p.eval (P.extrPt ⟨k.1, hk1⟩)) ≤ z p := by
              let vL : ℝ := P.p.eval (P.extrPt ⟨k.1 - 1, by omega⟩)
              let vR : ℝ := P.p.eval (P.extrPt ⟨k.1, hk1⟩)
              have hmin_e : ((min vL vR : ℝ) : EReal) = min (vL : EReal) (vR : EReal) := by
                rcases le_total vL vR with h | h
                · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
                · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
              change min (vL : EReal) (vR : EReal) ≤ (z p : EReal) at hlo
              rw [← hmin_e, EReal.coe_le_coe_iff] at hlo
              exact hlo
            linarith
          have hhi_lt : z q < z ⟨k.1 / 2 + 1, by omega⟩ := by
            have hmax : max (P.p.eval (P.extrPt ⟨k.1 - 1, by omega⟩))
                (P.p.eval (P.extrPt ⟨k.1, hk1⟩)) < z ⟨k.1 / 2 + 1, by omega⟩ :=
              max_lt (lt_of_lt_of_le hvL.2 hzR_le) hvR.2
            have hhi' : z q ≤ max (P.p.eval (P.extrPt ⟨k.1 - 1, by omega⟩))
                (P.p.eval (P.extrPt ⟨k.1, hk1⟩)) := by
              let vL : ℝ := P.p.eval (P.extrPt ⟨k.1 - 1, by omega⟩)
              let vR : ℝ := P.p.eval (P.extrPt ⟨k.1, hk1⟩)
              have hmax_e : ((max vL vR : ℝ) : EReal) = max (vL : EReal) (vR : EReal) := by
                rcases le_total vL vR with h | h
                · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
                · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]
              change (z q : EReal) ≤ max (vL : EReal) (vR : EReal) at hhi
              rw [← hmax_e, EReal.coe_le_coe_iff] at hhi
              exact hhi
            linarith
          have hp_gt : (k.1 - 1) / 2 < p.1 := hz_strict.lt_iff_lt.mp hlo_gt
          have hq_lt : q.1 < k.1 / 2 + 1 := hz_strict.lt_iff_lt.mp hhi_lt
          omega
        · -- k = 2*(r-1): lo = p(extrPt (2r-3)) > z_{r-2} ≥ z p, contradicting lo ≤ z p!
          have hlo := hp.1
          unfold OddPosLeadPoly.closedRange at hlo
          rw [dite_eq_right hk0, dite_eq_right hk1] at hlo
          dsimp only at hlo
          rw [EReal.coe_le_coe_iff] at hlo
          have hv := (hextr_val ⟨P.numExtr - 1, by omega⟩).1
          have hdiv : (P.numExtr - 1) / 2 = r - 2 := by omega
          have hzp : z p ≤ z ⟨(P.numExtr - 1) / 2, by omega⟩ :=
            hz_strict.monotone (Fin.mk_le_mk.mpr (by have := q.2; omega))
          linarith
    have hge : r ≤ P.tau := by
      unfold OddPosLeadPoly.tau
      obtain ⟨T, hTcard, hTcov⟩ := exists_minCover P.closedRange Set.univ P.closedRange_covers_univ
      rw [← hTcard]
      exact card_ge_of_separated_witnesses P.closedRange Set.univ z (fun _ => Set.mem_univ _) hsep hTcov
    omega

/-- **Sharpness of the Degree Bound (§3)**:
For every `r ≥ 1` (`D = 2 * r - 1`), there exists an `OddPosLeadPoly` `P` with
`P.p.natDegree = 2 * r - 1` and `P.tau = r`, attaining
`Nat.choose (n + P.tau - 1) n = Nat.choose (n + (D - 1) / 2) n`. -/
theorem exists_sharp_odd_poly (r : ℕ) (hr : 1 ≤ r) :
    ∃ P : OddPosLeadPoly, P.p.natDegree = 2 * r - 1 ∧ P.tau = r := by
  obtain ⟨ε, hε⟩ := (sharpPoly_small r hr).exists
  exact ⟨_, sharpPoly_natDegree r hr ε, hε⟩

/-- **Corollary (Sharpness of `K(n, τ) ≤ Nat.choose (n + (D - 1)/2) n`, §3)**:
For every `n ≥ 0` and every odd degree `D = 2 * r - 1` (`r ≥ 1`), there exists an
`OddPosLeadPoly` `P` of degree `D` attaining `Nat.choose (n + P.tau - 1) n = Nat.choose (n + (D - 1) / 2) n`. -/
theorem sharp_strategyCount_degree_bound (n r : ℕ) (hr : 1 ≤ r) :
    ∃ P : OddPosLeadPoly, P.p.natDegree = 2 * r - 1 ∧
      Nat.choose (n + P.tau - 1) n = Nat.choose (n + (P.p.natDegree - 1) / 2) n := by
  obtain ⟨P, hdeg, htau⟩ := exists_sharp_odd_poly r hr
  refine ⟨P, hdeg, ?_⟩
  rw [htau, hdeg]
  congr 1
  omega

end StructureCompetition.MatrixPolynomial
