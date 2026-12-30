module

public import LogRank.PhotonFilterAverage
public import LogRank.PhotonQubit

/-! Each genuine split of the exact common readout contributes a logarithmic
price term to the entropy of the fixed superposition of the two row vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical

variable {X Y I J : Type} [Fintype I] [Fintype J] {S T : Finset X}
variable {f : X → Y → Bool} {a p : ℝ}

theorem filtered_mix {A D B : Matrix I I ℝ}
    {F : Matrix Bool Bool ℝ → ℝ → Matrix I I ℝ}
    (V : View A) (U : View D) (W : View B)
    (ha : 1 ≤ a) (hp : 0 < p) (hp' : p < 1)
    (hA : A.trace = 1) (hD : D.trace = 1) (hb : B = p • A + (1-p) • D)
    (h₀ : Observation F A (qubit (1/√a))) (h₁ : Observation F D (qubit (-(1/√a)))) :
    p*(1-p)/a * log a ≤ p*V.val + (1-p)*U.val - W.val := by
  let Y := qubit (1/√a)
  let Z := qubit (-(1/√a))
  have hy : Y.PosSemidef := qubit_psd _
  have hz : Z.PosSemidef := qubit_psd _
  have hmix : (p • Y + (1-p) • Z).PosSemidef :=
    (hy.smul hp.le).add (hz.smul (sub_nonneg.mpr hp'.le))
  have hty : Y.trace ≤ 1 := by
    have ha' := zero_lt_one.trans_le ha
    have h : 1/a ≤ 1 := (div_le_iff₀ ha').mpr (by simpa only [one_mul])
    dsimp only [Y]
    rw [qubit_trace, div_pow, one_pow, Real.sq_sqrt ha'.le]
    linarith only [h]
  have htz : Z.trace = Y.trace := by
    dsimp only [Y, Z]
    rw [qubit_trace, qubit_trace, neg_sq]
  apply (qubit_gain ha hp.le hp'.le (see hy) (see hz) (see hmix)).trans
  exact h₀.gain h₁ V U W (see hy) (see hz) (see hmix) hA hD hty htz hb rfl hp hp'

theorem read_charge (z : X → I → ℝ) (u : X → J → ℝ) (L : Matrix J I ℝ)
    (ha : 1 ≤ a)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ v, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (hsub : S ⊆ T) (hs : S.Nonempty) (hd : (T \ S).Nonempty)
    (hlow : ∀ i ∈ S, L *ᵥ z i = u i) (hhigh : ∀ i ∈ T \ S, L *ᵥ z i = -u i) :
    let p := (S.card:ℝ) / T.card
    p*(1-p)/a * log a ≤ p*(view (signal z u) S).val +
      (1-p)*(view (signal z u) (T \ S)).val - (view (signal z u) T).val := by
  intro p
  have ht := hs.mono hsub
  have hp : 0 < p := div_pos (card_pos hs) (card_pos ht)
  have hp' : p < 1 := by
    apply (div_lt_one (card_pos ht)).mpr
    have h₁ := Finset.card_sdiff_add_card_eq_card hsub
    have h₂ := hd.card_pos
    exact_mod_cast (show S.card < T.card by omega)
  have h₀ := signal_branch z u L ha hz hu hl hs (s := 1)
    (fun x hx => by rw [hlow x hx, one_smul])
  have h₁ := signal_branch z u L ha hz hu hl hd (s := -1)
    (fun x hx => by rw [hhigh x hx, neg_one_smul])
  rw [mul_one] at h₀
  rw [mul_neg_one] at h₁
  exact filtered_mix _ _ _ ha hp hp'
    (trace_one (signal_unit z u hz hu) hs) (trace_one (signal_unit z u hz hu) hd)
    (split_avg _ hsub ht) h₀ h₁

theorem filter_charge (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (ha : 1 ≤ a)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ y v, (L y *ᵥ v) ⬝ᵥ (L y *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : ∀ y x, L y *ᵥ z x = Paths.signed f x y • u x)
    (hsub : S ⊆ T) (hs : S.Nonempty) (hd : (T \ S).Nonempty)
    (y : Y) (c : Bool) (hlow : ∀ i ∈ S, f i y = c) (hhigh : ∀ i ∈ T \ S, f i y ≠ c) :
    let p := (S.card:ℝ) / T.card
    p*(1-p)/a * log a ≤ p*(view (signal z u) S).val +
      (1-p)*(view (signal z u) (T \ S)).val - (view (signal z u) T).val := by
  let s : ℝ := if c then -1 else 1
  have hs' : s*s = 1 := by cases c <;> norm_num [s]
  have hb (v : I → ℝ) :
      ((s • L y) *ᵥ v) ⬝ᵥ ((s • L y) *ᵥ v) ≤ a * (v ⬝ᵥ v) := by
    rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hs', one_mul]
    exact hl y v
  apply read_charge z u (s • L y) ha hz hu hb hsub hs hd
  · intro i hi
    have hx : Paths.signed f i y = s := by simp [Paths.signed, hlow i hi, s]
    rw [smul_mulVec, he, hx, smul_smul, hs', one_smul]
  intro i hi
  have hx : Paths.signed f i y = -s := by
    have hn := hhigh i hi
    cases c <;> cases h : f i y <;> simp_all only [Paths.signed, of_apply, s,
      Bool.false_eq_true, ite_false, ite_true, neg_neg, ne_eq, not_true_eq_false]
  rw [smul_mulVec, he, hx, smul_smul, mul_neg, hs', neg_one_smul]

end LogRank.Photon
