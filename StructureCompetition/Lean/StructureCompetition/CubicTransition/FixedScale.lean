module

public import StructureCompetition.CubicTransition.ProfilesFixed
public import StructureCompetition.CubicTransition.EdgeProblem

/-!
# Fixed fold height and the exact rescaled mass test

Measure lengths in units of n/k. A two-sided witness fits every role
provided its total mass fits: on a boundary we discard the unused sign.
The opposite implication will keep the actual one-sided boundary tests.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {t ζ w c x y : ℝ} {n K u v : ℕ}
variable {d k : ℕ → ℕ} {N : ℕ} {s : Role}

noncomputable def fixedHeight (t ζ : ℝ) (n : ℕ) := ζ * (n : ℝ) ^ (-(1/t))

noncomputable def fixedProblem (d k : ℕ → ℕ) (t ζ : ℝ) :=
  edgeProblem d k (fun N => fixedHeight t ζ (d N)) (fun N => (k N : ℝ)) t

lemma fixedHeight_nonneg (t : ℝ) (hζ : 0 ≤ ζ) (n : ℕ) : 0 ≤ fixedHeight t ζ n :=
  mul_nonneg hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma fixedTerm_nonneg (t : ℝ) (hζ : 0 ≤ ζ) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ fixedTerm t ζ c x :=
  Real.rpow_nonneg (add_nonneg hζ (Real.rpow_nonneg (div_nonneg hc hx) _)) _

/-- Exact cancellation of n and k for either sign of (E). -/
theorem fixed_signCost (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hn : 0 < n) (hk : 0 < K)
    (hw : 0 ≤ w) (hu : 0 < u) (p : ℕ) :
    signCost (fixedHeight t ζ n) t w p u =
      ((p:ℝ)/n + ((K:ℝ)/n * u)/K) *
        fixedTerm t ζ (K * w^t) ((K:ℝ)/n * u) := by
  have ht' : 0 < t := by linarith
  have hn' : (0:ℝ) < n := by positivity
  have hk' : (0:ℝ) < K := by positivity
  have hu' : (0:ℝ) < u := by positivity
  have h₁ : (((K:ℝ) * w^t) / ((K:ℝ)/n * u)) ^ (1/t) =
      w * (n:ℝ) ^ (1/t) / (u:ℝ) ^ (1/t) := by
    rw [show ((K:ℝ) * w^t) / ((K:ℝ)/n * u) = w^t * n / u by field_simp,
      Real.div_rpow (by positivity) hu'.le, Real.mul_rpow (by positivity) hn'.le,
      one_div, Real.rpow_rpow_inv hw ht'.ne']
  have h₂ : fixedHeight t ζ n + w * (u:ℝ) ^ (-(1/t)) =
      (ζ + w * (n:ℝ) ^ (1/t) / (u:ℝ) ^ (1/t)) * (n:ℝ) ^ (-(1/t)) := by
    rw [fixedHeight, Real.rpow_neg hn'.le, Real.rpow_neg hu'.le]
    field_simp
  rw [signCost, fixedTerm, h₁, h₂, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hn'.le, neg_mul, one_div_mul_cancel ht'.ne', Real.rpow_neg_one, Nat.cast_add]
  field_simp

lemma fixed_mirror_ratio (hn : 0 < n) (q : Fin (n+1)) :
    ((n-q.val:ℕ):ℝ) / n = 1 - (q.val:ℝ)/n := by
  rw [Nat.cast_sub (Nat.le_of_lt_succ q.isLt), sub_div, div_self (by positivity)]

lemma fixed_scaled_gap (p q : Fin (n+1)) (h : p < q) (K : ℕ) :
    (K:ℝ)/n * ((q.val-p.val:ℕ):ℝ) = K * ((q.val:ℝ)/n - (p.val:ℝ)/n) := by
  rw [Nat.cast_sub (Fin.le_def.mp h.le)]
  ring

/-- A pair of positive integer witnesses may always be used, including
at a wall. In the wall case the unused sign is simply discarded. -/
lemma fixed_pair_fits {p q : Fin (n+1)}
    (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hn : 0 < n) (hw : 0 < w) (hpq : p < q)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v ≤ q.val-p.val)
    (hm : signCost (fixedHeight t ζ n) t w p.val u +
      signCost (fixedHeight t ζ n) t w (n-q.val) v ≤ 1) (s : Role) :
    w ≤ edgeValue (fixedHeight t ζ n) t s p q := by
  have hb := fixedHeight_nonneg t hζ n
  unfold edgeValue
  split
  · apply (endValue_isGreatest ht hb hn (mirror q)).2
    refine .inr ⟨hw, v, hv, ?_, ?_⟩
    · simp only [mirror]
      omega
    · exact (le_add_of_nonneg_left (cost_nonneg (t := t) hb hw hu p.val)).trans hm
  split
  · apply (endValue_isGreatest ht hb hn p).2
    exact .inr ⟨hw, u, hu, by omega,
      (le_add_of_nonneg_right (cost_nonneg (t := t) hb hw hv (n-q.val))).trans hm⟩
  exact (gapValue_isGreatest ht hb hn hpq).2 (.inr ⟨hw, u, v, hu, hv, hs, hm⟩)

lemma fixed_cost_nonneg (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hd : 0 < d N)
    (he : (fixedProblem d k t ζ).Edge N s x y) (hxy : x < y) :
    0 ≤ (fixedProblem d k t ζ).cost N s x y := by
  obtain ⟨_, _, h, _⟩ := edge_facts hd he hxy
  have hb := fixedHeight_nonneg t hζ (d N)
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Real.rpow_nonneg
  unfold edgeValue
  split
  · exact (endValue_isGreatest ht hb hd _).2 (.inl rfl)
  split
  · exact (endValue_isGreatest ht hb hd _).2 (.inl rfl)
  exact (gapValue_isGreatest ht hb hd h).2 (.inl rfl)

/-- Sufficient test at scaled error c. Here U and V are exact grid
lengths and x,y are the actual left and right endpoints. -/
theorem fixed_pair_bound {U V : ℝ}
    (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hd : 0 < d N) (hk : 0 < k N)
    (he : (fixedProblem d k t ζ).Edge N s x y) (hxy : x < y) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v)
    (hU : (k N:ℝ)/d N * u = U) (hV : (k N:ℝ)/d N * v = V)
    (hs : U+V ≤ (k N:ℝ) * (y-x))
    (hm : (x+U/k N) * fixedTerm t ζ c U + (1-y+V/k N) * fixedTerm t ζ c V ≤ 1) :
    c ≤ (fixedProblem d k t ζ).cost N s x y := by
  obtain ⟨hp,hq,hpq,_⟩ := edge_facts hd he hxy
  let p := index (d N) x
  let q := index (d N) y
  have ht' : 0 < t := by linarith
  have hk' : (0:ℝ) < k N := by positivity
  have hδ : 0 < (k N:ℝ)/d N := by positivity
  let w := (c/(k N:ℝ))^(1/t)
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hw' : (k N:ℝ) * w^t = c := by
    rw [show w = (c/(k N:ℝ))^(1/t) from rfl, one_div, Real.rpow_inv_rpow (by positivity) ht'.ne',
      mul_div_cancel₀ _ hk'.ne']
  have hlen : u+v ≤ q.val-p.val := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_right₀ hδ).mp
    rw [Nat.cast_add, mul_add, hU, hV, fixed_scaled_gap p q hpq]
    exact hs.trans_eq (by unfold p q; rw [hp,hq])
  have hmass : signCost (fixedHeight t ζ (d N)) t w p.val u +
      signCost (fixedHeight t ζ (d N)) t w (d N-q.val) v ≤ 1 := by
    rw [fixed_signCost ht hζ hd hk hw.le hu, fixed_signCost ht hζ hd hk hw.le hv,
      fixed_mirror_ratio hd q, hw', hU, hV]
    unfold p q
    rwa [hp,hq]
  have hwle := fixed_pair_fits ht hζ hd hw hpq hu hv hlen hmass s
  exact hw'.symm.trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.le hwle ht'.le) hk'.le)

end StructureCompetition.CubicTransition
