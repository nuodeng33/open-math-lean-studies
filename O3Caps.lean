module

public import Force
public import Merge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable {a d ε γ : ℝ} {V : Dict E m}

theorem alignment_gap (hl : 0 < lam) (ha : lam ≤ a/4) (hd : 1/2 ≤ d) (hd' : d ≤ 1)
    (hr : a ≤ ‖y‖) (hz : Minimizes lam y U z)
    (hg : ∀ j, 0 < z j → ⟪direction y,(U j:E)⟫ ≤ d) :
    lam * (1 - d) * a / 2 ≤ loss lam y U - radial lam ‖y‖ := by
  have hd0 : 0 < d := by linarith
  have hh : lam ≤ d * ‖y‖ := by nlinarith [norm_nonneg y]
  have ht := directional_bound hl hd0 hz.1 hg
  rw [hz.2] at ht
  refine le_trans ?_ (sub_le_sub ht (le_refl (radial lam ‖y‖)))
  rw [directional_gap hd0 hd' hl hh]
  have hi : 1 / d ≤ 2 := (div_le_iff₀ hd0).mpr (by linarith)
  have h1 : 1 - d ≤ 1 / d - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hd0]
    nlinarith [sq_nonneg (1-d)]
  have h2 : a / 2 ≤ ‖y‖ - lam * (1 + 1 / d) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hi hl.le]
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hl.le) h2
    (by linarith) (mul_nonneg hl.le ((sub_nonneg.mpr hd').trans h1))

theorem cap_matching (V U : Dict E m) (hs : ∀ i j, i ≠ j → ⟪(V i:E),(V j:E)⟫ < 1 - 4*ε)
    (hc : ∀ i, ∃ j, 1-ε ≤ ⟪(U j:E),(V i:E)⟫) : Recovers V U ε := by
  choose f hf using hc
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have h1 (i : Fin m) : ‖(U (f i):E) - (V i:E)‖^2 ≤ 2*ε := by
      rw [norm_sub_sq_real,unit_norm,unit_norm]
      linarith [hf i]
    have h2 := h1 i
    rw [he] at h2
    have h3 : ‖(V i:E) - (V j:E)‖^2 ≤ 8*ε := by
      have hx := norm_sub_le_norm_sub_add_norm_sub (V i:E) (U (f j):E) (V j:E)
      rw [norm_sub_rev (V i:E) (U (f j):E)] at hx
      refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_
      nlinarith [h1 j,sq_nonneg (‖(U (f j):E)-(V i:E)‖ - ‖(U (f j):E)-(V j:E)‖)]
    rw [norm_sub_sq_real,unit_norm,unit_norm] at h3
    linarith [hs i j hn]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩

theorem cap_isolation {c : ℝ} (hs : ∀ i j, i ≠ j → |⟪(V i:E),(V j:E)⟫| ≤ c)
    (he : ε < (1 - c)/4) (i j) (hne : i ≠ j) :
    ⟪(V i:E),(V j:E)⟫ < 1 - 4*ε := by
  linarith [(le_abs_self _).trans (hs i j hne)]

variable [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → E} {ν : Measure Ω} [IsFiniteMeasure ν]

theorem recover_signal (hl : 0 < lam) (hX : Measurable X) (hm : Moment (ν.map X))
    (ha : lam ≤ a/4) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hs : ∀ i j, i ≠ j → ⟪(V i:E),(V j:E)⟫ < 1 - 4*ε)
    (hA : ∀ i, ∃ A, MeasurableSet A ∧ γ ≤ ν.real A ∧ ∀ ω ∈ A,
      a ≤ ‖X ω‖ ∧ direction (X ω) = (V i:E))
    (hb : objective lam (ν.map X) U - benchmark lam (ν.map X) < γ * lam * ε * a / 2) :
    Recovers V U ε := by
  refine cap_matching V U hs (fun i => ?_)
  obtain ⟨A,hA₁,hA₂,hA₃⟩ := hA i
  have ha' : 0 < a := by linarith
  have hb' : objective lam (ν.map X) U - benchmark lam (ν.map X) < ν.real A * (lam * ε * a/2) :=
    hb.trans_le (by rw [show γ * lam * ε * a / 2 = γ * (lam * ε * a/2) from by ring]
                    exact mul_le_mul_of_nonneg_right hA₂ (by positivity))
  suffices ∃ j, 1-ε ≤ ⟪(U j:E),(V i:E)⟫ ∧ UsedOn lam X ν A U j from
    ⟨this.choose,this.choose_spec.1⟩
  refine force_atom hl hX hm hA₁ _ (fun ω hω z hz hn => ?_) hb'
  have h := alignment_gap (d:=1-ε) hl ha (by linarith) (by linarith)
    (hA₃ ω hω).1 hz (fun j hj => by
      rw [(hA₃ ω hω).2,real_inner_comm]
      exact (not_le.mp (hn j hj)).le)
  simpa using h

#print axioms recover_signal
end Dictionary
