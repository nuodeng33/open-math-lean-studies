import ParityAligned
/-! At a neutral smooth mask a nonperiodic word need not be studied
through higher Taylor coefficients. Every genuine use of the other
mask has a strict first-order gain, and the lightly expanding branches
are jointly excluded by the bounded-entropy Haar argument. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

variable {A B : Finset Site}

attribute [local instance] netHaar

theorem Aligned.gains (h : Aligned η Y U t A B j)
    (hlow : 0 ≤ SingleTail.exponent η U A) :
    ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
       smoothC η Y t A j (n+1) - smoothC η Y t A j n ≥
         -ε*P Y j n + (if mid Y j n=B then c else -ε)*N Y j n := by
  have ha : 0 ≤ incLimit η U A A := by rw [inc_self];linarith
  have hb : 0 < incLimit η U A B := by
    unfold incLimit at ha ⊢
    rw [dot_size] at ha
    linarith only [ha,mul_lt_mul_of_pos_left h.cross (half_pos (pow_pos h.he 2))]
  let c := incLimit η U A B / 2
  refine ⟨c,half_pos hb,fun ε hε => ?_⟩
  have hA := (h.limitRate A).eventually (lt_mem_nhds ((neg_lt_zero.mpr hε).trans_le ha))
  have hB := (h.limitRate B).eventually (lt_mem_nhds (show c < incLimit η U A B by
    unfold c;linarith only [hb]))
  have hu : Tendsto (fun n => J j n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) (J_tendsto j)
  filter_upwards [h.C_pair,h.which,h.mid_below,(J_tendsto j).eventually hA,
    hu.eventually hA,hu.eventually hB] with n hd hw he h0 h1 h2
  rw [hd]
  apply le_add_of_le_of_nonneg _ (mul_nonneg h.he.le (sub_nonneg.mpr he))
  refine add_le_add (mul_le_mul_of_nonneg_right h0.le (h.Ppos n).le)
    (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ N Y j n from abs_nonneg _))
  rcases hw with hc|hc
  · rw [hc,if_neg h.ne];exact h1.le
  · rw [hc,if_pos rfl];exact h2.le

theorem Aligned.rare (h : Aligned η Y U t A B j)
    (hlow : 0 ≤ SingleTail.exponent η U A) :
    ∀ K : ℕ, Rare (fun n => decide (mid Y j (K+n) = B)) := by
  obtain ⟨c,hc,hg⟩ := h.gains hlow
  obtain ⟨l,R,hl,hR,hr⟩ := h.ratio
  obtain ⟨T,hT,ht⟩ := h.C_bounds
  have hp : ∀ᶠ n in atTop, 0<smoothC η Y t A j n :=
    ht.mono fun n hn => (half_pos (h.Ppos n)).trans_le hn.1
  let r := c*l/2
  have hpr : 0 < r := by unfold r;positivity
  refine rare_of_exits (s:=fun n => decide (mid Y j n=B)) (b:=1+r/T)
    (by linarith only [div_pos hpr hT]) hp h.C_lim ?_ ?_
  · intro a _ ha
    let ε := (1-a)/(2*(1+R))
    have he : 0<ε := div_pos (sub_pos.mpr ha) (by positivity)
    have hz : ε*(2*(1+R))=1-a := div_mul_cancel₀ _ (by positivity)
    filter_upwards [ht,hr,hg ε he] with n ht hr hg
    have hm : -ε ≤ (if mid Y j n = B then c else -ε) := by split <;> linarith
    have hu := mul_le_mul_of_nonneg_right hm (show 0≤N Y j n from abs_nonneg _)
    have hw := mul_le_mul_of_nonpos_left hr.2.1 (neg_nonpos.mpr he.le)
    have h1 := mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr ha.le)
    have h2 := congrArg (fun x : ℝ => x*P Y j n) hz
    dsimp only at h2
    linarith only [hg,hu,hw,h1,h2]
  · filter_upwards [ht,hr,hg r hpr] with n ht hr hg h0 _
    have hb : mid Y j n=B := of_decide_eq_true h0
    rw [if_pos hb] at hg
    have hu := mul_le_mul_of_nonneg_left hr.1 hc.le
    have hw : r/T*smoothC η Y t A j n ≤ r * P Y j n := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hT]
      linarith only [mul_le_mul_of_nonneg_left ht.2.1 hpr.le]
    rw [add_mul,one_mul]
    unfold r at *
    linarith only [hg,hu,hw]

theorem aligned_negative (η : ℝ) :
    ∀ᵐ S : State ∂volume, ∀ U t A B j,
      Aligned η (fun n => Z η n S) U t A B j → SingleTail.exponent η U A < 0 := by
  filter_upwards [no_sparse_aligned η] with S hs U t A B j h
  by_contra! hlow
  have hb' : 0 ≤ SingleTail.exponent η U B := by
    unfold SingleTail.exponent at hlow ⊢
    linarith only [hlow,mul_le_mul_of_nonneg_left h.strictK.le (sq_nonneg η)]
  let W : State := fun _ => (0,U)
  have hw : Tendsto (fun n => Z η n S) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [Subsingleton.elim i (0:Fin 1)]
    exact h.ha.prodMk_nhds h.hu
  let Y := fun n => Z η n S
  refine hs j (fun i => if i then B else A) W hw rfl h.hb h.hqu (fun i => ?_) (fun i => ?_)
    ⟨fun n => decide (mid Y j n = B),h.rare hlow,?_⟩
  · cases i
    · exact h.admissible.1
    · exact h.admissible.2
  · cases i
    · exact hlow
    · exact hb'
  · filter_upwards [h.low,h.which] with n hn hm
    refine ⟨hn,?_⟩
    change mid Y j n = if decide (mid Y j n=B) then B else A
    rcases hm with hh|hh
    · rw [hh];simp [h.ne]
    · rw [hh];simp

#print axioms Aligned.rare
#print axioms aligned_negative
end MAIS.CoinLine.Parity.Sparse
end
