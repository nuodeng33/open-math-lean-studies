module

public import SignBudget.Certificate

@[expose] public section

/-!
# Termination of a search for positive-quotient certificates

All inputs to the tests can be rational. Strict brackets leave an open
interval of choices for each sample. Only finitely many choices for
the last sample make either guarding polynomial vanish identically.
-/

set_option autoImplicit false
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Certificate

open Pencil Pencil.Family Endpoint

variable {m p v w : ℕ} {x z R r b : ℝ}

def normalized (m p v w : ℕ) (x : ℝ) :=
  best m p (x^v) ^ ((↑(2*p : ℕ) : ℝ)⁻¹) / x^w

theorem normalized_pos (m v w : ℕ) (hp : 0 < p) (hx : 0 < x) (hx' : x ≤ 1) :
    0 < normalized m p v w x := by
  have hp' : 0 < best m p (x^v) :=
    (pow_pos (Bell.error_pos m (pow_pos hx v) (pow_le_one₀ hx.le hx')) _).trans_le
      (best_low _ hp (pow_pos hx _) (pow_le_one₀ hx.le hx'))
  exact div_pos (Real.rpow_pos_of_pos hp' _) (pow_pos hx _)

theorem normalized_check (m v w : ℕ) (hp : 0 < p) (hb : 0 < b) (hx : 0 < x) :
    check m p v w b x = true ↔ normalized m p v w x < b := by
  rw [check_iff,normalized, div_lt_iff₀ (pow_pos hx w)]
  have hi : 0 ≤ best m p (x^v) := infVal_nonneg (score_nonneg _ _ _)
  rw [←pow_lt_pow_iff_left₀ (Real.rpow_nonneg hi _) (by positivity : 0 ≤ b*x^w)
      (by positivity : 2*p ≠ 0), Real.rpow_inv_natCast_pow hi (by positivity)]

theorem atNode_of_lt (hp : 0 < p) (hx : 0 < x) (hr : 1 < R) (hb : 0 < b)
    (h : b/R < normalized m p v w x) (h' : normalized m p v w x < b) :
    atNode m p v w R b x := by
  have hR : 0 < R := zero_lt_one.trans hr
  refine ⟨hb,(normalized_check m v w hp hb hx).mpr h',?_⟩
  apply Bool.eq_false_iff.mpr
  exact fun he => h.not_gt ((normalized_check m v w hp (div_pos hb hR) hx).mp he)

theorem exists_atNode (m v w : ℕ) (hp : 0 < p) (hr : 1 < R)
    (hx : 0 < x) (hx' : x ≤ 1) : ∃ b : ℚ, atNode m p v w R b x := by
  have hu := normalized_pos m v w hp hx hx'
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_mul_of_one_lt_right hu hr)
  exact ⟨b,atNode_of_lt hp hx hr (hu.trans hb)
    ((div_lt_iff₀ (zero_lt_one.trans hr)).mpr hb') hb⟩

theorem line_finite (m w : ℕ) (hv : 0 < v) (hp : 0 < p) :
    {b : ℝ | line m p v w b = 0}.Finite := by
  let F := momentFamily m p
  obtain ⟨j,hj,hn⟩ := coeffs_nonzero F
  obtain ⟨h,hh,he⟩ := (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).exists_notMem_finite
    (finite_setOfPred_isRoot hn)
  let x := h^((v:ℝ)⁻¹)
  have hx : 0 < x := Real.rpow_pos_of_pos hh.1 _
  have hxv : x^v = h := Real.rpow_inv_natCast_pow hh.1.le hv.ne'
  let A : Poly := ∑ i ∈ Finset.range (Family.length F+1),
    monomial (2*p*i) (((coeffs F i).eval h) * (x^w)^(2*p*i))
  have hA : A ≠ 0 := by
    have ha : A.coeff (2*p*j) = (coeffs F j).eval h * (x^w)^(2*p*j) := by
      unfold A
      rw [finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_range_succ_iff.mpr hj),
        coeff_monomial_same]
      intro k _ hk
      rw [coeff_monomial]
      exact Finsupp.single_eq_of_ne (fun e => hk (Nat.eq_of_mul_eq_mul_left
        (by positivity : 0 < 2*p) e.symm))
    intro hz
    rw [hz,coeff_zero] at ha
    exact (mul_ne_zero (show (coeffs F j).eval h ≠ 0 from he) (by positivity)) ha.symm
  apply (finite_setOfPred_isRoot hA).subset
  intro y hy
  change line m p v w y = 0 at hy
  have hz := congrArg (Polynomial.eval x) hy
  rw [line_eval,eval_zero,hxv] at hz
  change A.eval y = 0
  rw [←hz]
  simp only [A,eval_finsetSum,eval_monomial]
  apply Finset.sum_congr rfl
  intro i _
  rw [←pow_mul, mul_pow y]
  ring

theorem rational_bracket (m w : ℕ) (hv : 0 < v) (hp : 0 < p) (hr : 1 < R)
    {c : ℝ} (hc : 0 < c) :
    ∃ b : ℚ, c < (b:ℝ) ∧ (b:ℝ)/R < c ∧
      line m p v w (b:ℝ) ≠ 0 ∧ line m p v w ((b:ℝ)/R) ≠ 0 := by
  have hR := zero_lt_one.trans hr
  let B := {y : ℝ | line m p v w y = 0}
  let T := B ∪ (fun y => y*R) '' B
  have hf : B.Finite := line_finite m w hv hp
  have ht : T.Finite := hf.union (hf.image _)
  have hs := Set.Ioo_infinite (lt_mul_of_one_lt_right hc hr)
  obtain ⟨b,hb,hb'⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (isOpen_Ioo.sdiff ht.isClosed) (hs.sdiff ht).nonempty
  refine ⟨b,hb.1,(div_lt_iff₀ hR).mpr hb.2,fun e => hb' (Or.inl e),?_⟩
  exact fun e => hb' (Or.inr ⟨_,e,div_mul_cancel₀ (b:ℝ) hR.ne'⟩)

theorem normalized_limit (m p v w : ℕ) (hp : 0 < p) (hv : 0 < v)
    (he : exponent v w = order m) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (normalized m p v w) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨q,c,hc,ht⟩ := root_first m hp
  have hb : FitsBetween m q (ratioAt m p) := by
    refine ⟨_,_,hc,ht,?_⟩
    intro t ht
    obtain ⟨h₁,h₂⟩ := root_compare m hp ht
    refine ⟨mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le,?_⟩
    rw [scaled,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  have hq : (q:ℝ) = (w:ℝ)/v :=
    (tendsto_nhds_unique (exponent_unique (by unfold ratioAt count; positivity) hb)
      (order_limit m)).trans he.symm
  have hx := tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (by positivity : 0 < (v:ℝ)))
  refine ⟨c,hc,(ht.comp hx).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  change rootMoment m p (-(v*Real.log x)) * Real.exp ((q:ℝ) * -(v*Real.log x)) = _
  rw [rootMoment,neg_neg,Real.exp_natCast_mul,Real.exp_log hx',hq,
    show (w:ℝ)/v * -(v*Real.log x) = -((w:ℝ)*Real.log x) by field_simp,
    Real.exp_neg, Real.exp_natCast_mul,Real.exp_log hx',normalized,div_eq_mul_inv]


theorem exists_last (m p v w : ℕ) (hp : 0 < p) (hv : 0 < v)
    (he : exponent v w = order m) (hr : 1 < R) (hs : 1 < r) :
    ∃ (J : ℕ) (b : ℚ), lastNode m p v w R (b:ℝ) (Bell.node r J) := by
  obtain ⟨c,hc,ht⟩ := normalized_limit m p v w hp hv he
  obtain ⟨b,hb,hb',hn,hn'⟩ := rational_bracket m w hv hp hr hc
  have hl : ∀ᶠ x : ℝ in 𝓝[>] 0, lastNode m p v w R (b:ℝ) x := by
    filter_upwards [safe_small hn,safe_small hn',ht.eventually_const_lt hb',
      ht.eventually_lt_const hb,self_mem_nhdsWithin] with x h h' hl hu hx
    exact ⟨atNode_of_lt hp hx hr (hc.trans hb) hl hu,h,h'⟩
  obtain ⟨x,hx,hx'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (show 0 < x from hx)
    (inv_lt_one_of_one_lt₀ hs)
  rw [inv_pow] at hJ
  exact ⟨J,b,hx' ⟨Bell.node_pos hs J,hJ⟩⟩

theorem integers (m : ℕ) : ∃ v w : ℕ, 0 < v ∧ exponent v w = order m := by
  let q := orderQ m
  have hq : 0 < q := by
    have hp : (0:ℝ) < q := zero_lt_one.trans_le (bounds m).1
    exact_mod_cast hp
  have hn : (q.num.natAbs:ℤ) = q.num := by rw [Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr hq)]
  have he : (q.num.natAbs:ℝ) = (q.num:ℝ) := by
    rw [← Int.cast_natCast, hn]
  refine ⟨q.den,q.num.natAbs,q.den_pos,?_⟩
  change (q.num.natAbs:ℝ) / q.den = (q:ℝ)
  rw [he,Rat.cast_def]

theorem moment_power (m : ℕ) (hr : 1 < R) :
    ∃ p : ℕ, 0 < p ∧ mass m p ≤ R^(2*p) := by
  obtain ⟨j,hj,hm⟩ := ((loss_tendsto.eventually_lt_const hr).and (eventually_ge_atTop m)).exists
  let p : ℕ := 2^j
  have hp : 0 < p := by unfold p; positivity
  have hh : ratioAt m p ≤ R := (dyadic_bound hm).trans hj.le
  have hv := pow_le_pow_left₀ (by unfold ratioAt count;positivity) hh (2*p)
  unfold ratioAt at hv
  rw [Real.rpow_inv_natCast_pow (by positivity) (by positivity)] at hv
  refine ⟨p,hp,le_trans ?_ hv⟩
  unfold mass
  linarith [Nat.cast_nonneg (α := ℝ) (count (2^m) p)]

theorem mesh_choice (m v : ℕ) (hr : 1 < R) :
    ∃ r : ℚ, 1 < (r:ℝ) ∧ Bell.factor m ((r:ℝ)^v) + ((r:ℝ)^v-1) ≤ R := by
  let f := fun x : ℝ => Bell.factor m (x^v) + (x^v-1)
  have hc : Continuous f := by unfold f Bell.factor; fun_prop
  have hh : f 1 < R := by simpa [f,Bell.factor] using hr
  have hu : IsOpen (Ioi 1 ∩ {x : ℝ | f x < R}) :=
    isOpen_Ioi.inter (isOpen_lt hc continuous_const)
  have hn : (Ioi 1 ∩ {x : ℝ | f x < R}).Nonempty := by
    have hi : ∀ᶠ x : ℝ in 𝓝[>] 1, x ∈ Ioi 1 ∧ f x < R :=
      eventually_mem_nhdsWithin.and ((hc.continuousAt.eventually (gt_mem_nhds hh)).filter_mono
        nhdsWithin_le_nhds)
    exact hi.exists
  obtain ⟨r,h,hu⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hu hn
  exact ⟨r,h,le_of_lt hu⟩

/-- Every rational slack greater than one admits a finite accepting
certificate. The proof also works with the slack as an exact real. -/
theorem exists_valid (m : ℕ) (hr : 1 < R) :
    ∃ d : Data, d.Valid m R ∧ exponent d.v d.w = order m := by
  obtain ⟨p,hp,hM⟩ := moment_power m hr
  obtain ⟨v,w,hv,he⟩ := integers m
  obtain ⟨r,hs,hf⟩ := mesh_choice m v hr
  have hg : 1 < (r:ℝ)^v := one_lt_pow₀ hs hv.ne'
  obtain ⟨D,hD,hR,hR'⟩ := Bell.smoothing_power m hg
  obtain ⟨J,c,hc⟩ := exists_last m p v w hp hv he hr hs
  have ha (j : ℕ) := exists_atNode m v w hp hr (Bell.node_pos hs j) (Bell.node_le hs j)
  choose b hb using ha
  let d : Data := ⟨p,v,w,D,J,r,fun j => if j.val = J then c else b j.val⟩
  have he₀ (j : ℕ) (hj : j ≤ J) : d.b j = if j=J then c else b j := by
    simp only [Data.b,d, dite_eq_left hj]
  have hc' : d.b J = c := by rw [he₀ J le_rfl,ite_eq_left rfl]
  obtain ⟨hl,hu⟩ := bounds m
  rw [←he] at hl hu
  refine ⟨d,⟨hr,hp,hv,hl,hu,hM,hs,hf,hD,hR,hR',?_,?_,?_⟩,he⟩
  · intro j hj
    change atNode m p v w R (d.b j) (Bell.node r j)
    rw [he₀ j hj]
    split
    next ej => subst j; exact hc.1
    next => exact hb j
  · change safe (line m p v w (d.b J)) (Bell.node r J)
    rw [hc']
    exact hc.2.1
  · change safe (line m p v w (d.b J / R)) (Bell.node r J)
    rw [hc']
    exact hc.2.2

end SignBudget.Certificate
