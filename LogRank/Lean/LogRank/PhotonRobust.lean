module

public import LogRank.PhotonRobustRead

/-! Stability of the logarithmic entropy increment under imperfect sign
readout. The same row state is used no matter which query a node selects. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical

variable {X Y I J : Type} [Fintype I] [Fintype J] {S T : Finset X}
variable {f : X → Y → Bool} {a κ ε : ℝ}

theorem robust_choice (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (ha : 16 ≤ a) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ y v, (L y *ᵥ v) ⬝ᵥ (L y *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (hb : ∀ y i, (L y *ᵥ z i) ⬝ᵥ (L y *ᵥ z i) ≤ 4)
    (he : ∀ y i, κ ≤ Paths.signed f i y * (u i ⬝ᵥ (L y *ᵥ z i)))
    (hsub : S ⊆ T) (hs : S.Nonempty) (hd : (T \ S).Nonempty)
    (y : Y) (c : Bool) (hlow : ∀ i ∈ S, f i y = c) (hhigh : ∀ i ∈ T \ S, f i y ≠ c) :
    let p := (S.card:ℝ) / T.card
    κ^2 * p * (1-p) * log a / (4*a) ≤ p*(view (signal z u) S).val +
      (1-p)*(view (signal z u) (T \ S)).val - (view (signal z u) T).val := by
  let s : ℝ := if c then -1 else 1
  have hs' : s*s = 1 := by cases c <;> norm_num [s]
  have hm (v : I → ℝ) : ((s • L y) *ᵥ v) ⬝ᵥ ((s • L y) *ᵥ v) =
      (L y *ᵥ v) ⬝ᵥ (L y *ᵥ v) := by
    rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hs', one_mul]
  apply robust_read z u (s • L y) ha hk hk' hz hu
    (fun v => (hm v).trans_le (hl y v)) (fun i _ => (hm _).trans_le (hb y i)) hsub hs hd
  · intro i hi
    have hx : Paths.signed f i y = s := by simp [Paths.signed, hlow i hi, s]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← hx]
    exact he y i
  intro i hi
  have hx : Paths.signed f i y = -s := by
    have hn := hhigh i hi
    cases c <;> cases h : f i y <;> simp_all only [Paths.signed, of_apply, s,
      Bool.false_eq_true, ite_false, ite_true, neg_neg, ne_eq, not_true_eq_false]
  have hi' := he y i
  rw [hx, neg_mul] at hi'
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith only [hi']

theorem robust_charge (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (ha : 16 ≤ a) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ y v, (L y *ᵥ v) ⬝ᵥ (L y *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (hb : ∀ y i, (L y *ᵥ z i) ⬝ᵥ (L y *ᵥ z i) ≤ 1)
    (he : ∀ y i, κ ≤ Paths.signed f i y * (u i ⬝ᵥ (L y *ᵥ z i)))
    (hsub : S ⊆ T) (hs : S.Nonempty) (hd : (T \ S).Nonempty)
    (y : Y) (c : Bool) (hlow : ∀ i ∈ S, f i y = c) (hhigh : ∀ i ∈ T \ S, f i y ≠ c) :
    let p := (S.card:ℝ) / T.card
    κ^2 * p * (1-p) * log a / (4*a) ≤ p*(view (signal z u) S).val +
      (1-p)*(view (signal z u) (T \ S)).val - (view (signal z u) T).val :=
  robust_choice z u L ha hk hk' hz hu hl (fun y i => (hb y i).trans (by norm_num))
    he hsub hs hd y c hlow hhigh

private theorem error_point (u w : J → ℝ) (s : ℝ) (hs : s*s = 1)
    (hu : u ⬝ᵥ u = 1) (heps : 0 ≤ ε) (heps' : ε < 1)
    (he : (w - s • u) ⬝ᵥ (w - s • u) ≤ ε^2) :
    w ⬝ᵥ w ≤ 4 ∧ 1-ε ≤ s * (u ⬝ᵥ w) := by
  let v := s • u
  have hv : v ⬝ᵥ v = 1 := by
    dsimp only [v]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu, mul_one, hs]
  change (w-v) ⬝ᵥ (w-v) ≤ ε^2 at he
  have hc := Angle.cs v (w-v)
  rw [dotProduct_sub, hv, one_mul] at hc
  have hsq := hc.trans he
  have h₀ := Angle.nn (w-v-v)
  simp only [sub_dotProduct, dotProduct_sub, hv, dotProduct_comm w v] at h₀ he
  constructor
  · have h₁ : ε^2 ≤ 1 := by simpa using pow_le_pow_left₀ heps heps'.le 2
    linarith only [h₀, he, h₁]
  have h₁ : 1-ε ≤ v ⬝ᵥ w := by nlinarith only [hsq, heps]
  simpa only [v, smul_dotProduct, smul_eq_mul] using h₁

theorem error_charge (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (ha : 16 ≤ a) (heps : 0 ≤ ε) (heps' : ε < 1)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ y v, (L y *ᵥ v) ⬝ᵥ (L y *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : ∀ y i, (L y *ᵥ z i - Paths.signed f i y • u i) ⬝ᵥ
      (L y *ᵥ z i - Paths.signed f i y • u i) ≤ ε^2)
    (hsub : S ⊆ T) (hs : S.Nonempty) (hd : (T \ S).Nonempty)
    (y : Y) (c : Bool) (hlow : ∀ i ∈ S, f i y = c) (hhigh : ∀ i ∈ T \ S, f i y ≠ c) :
    let p := (S.card:ℝ) / T.card
    (1-ε)^2 * p * (1-p) * log a / (4*a) ≤ p*(view (signal z u) S).val +
      (1-p)*(view (signal z u) (T \ S)).val - (view (signal z u) T).val := by
  have hp (j : Y) (i : X) : Paths.signed f i j * Paths.signed f i j = 1 := by
    cases h : f i j <;> norm_num [Paths.signed, h]
  have hr (j : Y) (i : X) :=
    error_point (u i) (L j *ᵥ z i) _ (hp j i) (hu i) heps heps' (he j i)
  exact robust_choice z u L ha (sub_pos.mpr heps') (sub_le_self _ heps) hz hu hl
    (fun j i => (hr j i).1) (fun j i => (hr j i).2) hsub hs hd y c hlow hhigh

end LogRank.Photon
