module

public import TensorFrontiers.TR10.Cubic.Upper.Cap

/-! Identification of three separated component entries with the alternating moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type} [Fintype γ] [Fintype α] {p : κ → α → ℂ}
    {θ : α → Vec} {tag : α → Option γ} {P : γ → α → α → ℂ}
    {h w : γ → κ → α → ℂ}

theorem Primitives.diff (H : Primitives p tag P h w) (a : γ) (i j : α)
    (hi : tag i = none) (hj : tag j = none) :
    ∃ r : ℂ, ∀ u, p u i ≠ 0 → p u j ≠ 0 → h a u i - h a u j = r := by
  obtain ⟨r,s,h₀⟩ := H.coherent a i j j
  refine ⟨r, ?_⟩
  intro u hu hv
  have hh : mask tag a p u j ≠ 0 := by simpa [mask, hj] using hv
  rw [(h₀ u (by simpa [mask,hi] using hu) hh hh).1, add_sub_cancel_left]

theorem Primitives.ordinary_of_cross (H : Primitives p tag P h w) {a b : γ} (hab : a ≠ b)
    {i j : α} {u : κ} (hi : p u i ≠ 0) (hj : p u j ≠ 0)
    (hne : (h a u i - h a u j) * (h b u i - h b u j) ≠ 0)
    {v : α} (hv : p u v ≠ 0) : tag v = none := by
  cases he : tag v with
  | none => rfl
  | some d =>
    have h₁ := H.special v d he u hv
    by_cases ha : a = d
    · have hb : b ≠ d := by rw [← ha]; exact Ne.symm hab
      exact False.elim (hne (by rw [((h₁ i hi).2 b hb).1, ((h₁ j hj).2 b hb).1,
        sub_self, mul_zero]))
    exact False.elim (hne (by rw [((h₁ i hi).2 a ha).1, ((h₁ j hj).2 a ha).1,
      sub_self, zero_mul]))

theorem Primitives.edge_weight (H : Primitives p tag P h w) {a b : γ} (hab : a ≠ b)
    (d : γ) : CommonWeight p (h a) (h b) (h d) := by
  intro i j
  by_cases he : ∃ u, p u i ≠ 0 ∧ p u j ≠ 0 ∧
      (h a u i - h a u j) * (h b u i - h b u j) ≠ 0
  · obtain ⟨t,hi,hj,hn⟩ := he
    have hti := H.ordinary_of_cross hab hi hj hn hi
    have htj := H.ordinary_of_cross hab hi hj hn hj
    obtain ⟨r,hr⟩ := H.diff a i j hti htj
    obtain ⟨s,hs⟩ := H.diff b i j hti htj
    choose l m hl using fun v => H.coherent d v i i
    refine ⟨fun v => r*s*l v, ?_⟩
    intro u hui huj
    refine ⟨r*s*h d u i, ?_⟩
    intro v huv
    have hu : (h a u i - h a u j) * (h b u i - h b u j) ≠ 0 := by
      rw [hr u hui huj, hs u hui huj, ← hr t hi hj, ← hs t hi hj]
      exact hn
    have htv := H.ordinary_of_cross hab hui huj hu huv
    have hu₀ : mask tag d p u i ≠ 0 := by simpa [mask, hti] using hui
    have huv₀ : mask tag d p u v ≠ 0 := by simpa [mask, htv] using huv
    rw [(hl v u huv₀ hu₀ hu₀).1, hr u hui huj, hs u hui huj]
    ring
  · refine ⟨0, ?_⟩
    intro u hi hj
    refine ⟨0, ?_⟩
    intro v _
    have hz : (h a u i - h a u j) * (h b u i - h b u j) = 0 := by
      by_contra hn
      exact he ⟨u,hi,hj,hn⟩
    simp [hz]

/-- The rows at a component are the identity minus its three-coordinate projection. -/
def DualRow (θ : α → Vec) (P : γ → α → α → ℂ) (a : γ) (i : α) (x : Vec) : Prop :=
  ∀ v, P a i v = (if v = i then 1 else 0) - eval x (θ v)

theorem Primitives.off_flux (H : Primitives p tag P h w) {a : γ} {i : α} {x : Vec}
    (hi : tag i = some a) (hd : DualRow θ P a i x)
    {u : κ} (hu : p u i = 0) :
    variation P p h u i = -eval x (flux θ p (h a) u) := by
  unfold variation
  rw [Fintype.sum_eq_single a]
  · rw [eval_flux, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [hd v]
    by_cases hv : v = i
    · simp [hv,hu]
    simp [hv]
    ring
  · intro b hb
    have hr := H.outside b i (by simp [hi, Ne.symm hb])
    simp [hr,hu]

theorem Primitives.flux_other (H : Primitives p tag P h w) {a b : γ} {i : α}
    (hi : tag i = some a) (hab : a ≠ b) {u : κ} (hu : p u i ≠ 0) (x : Vec) :
    eval x (flux θ p (h b) u) = 0 := by
  rw [eval_flux]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : p u v = 0
  · simp [hv]
  rw [((H.special i a hi u hu v hv).2 b (Ne.symm hab)).1, mul_zero]

theorem null_centre₁ {x y z : Jet} (hx : Null x) (h₃ : x 3 = 0) : centre x y z = 0 := by
  simp [centre, stable, direct, h₃, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide)]

theorem null_centre₂ {x y z : Jet} (hy : Null y) (h₃ : y 3 = 0) : centre x y z = 0 := by
  rw [centre_swap₁, null_centre₁ hy h₃]

variable [Fintype κ] {c : κ → ℂ}

theorem Primitives.mixed_moment (H : Primitives p tag P h w)
    {i j k : α} {a b d : γ} {x y z : Vec}
    (hi : tag i = some a) (hj : tag j = some b) (hk : tag k = some d)
    (hab : a ≠ b) (hbd : b ≠ d)
    (hx : DualRow θ P a i x) (hy : DualRow θ P b j y) (hz : DualRow θ P d k z) :
    target c p (variation P p h) (variation P p w) 0 i j k =
      -moment c (flux θ p (h a)) (flux θ p (h b)) (flux θ p (h d)) x y z := by
  unfold target moment
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u _
  change c u * centre (primitiveJets P p h w u i) (primitiveJets P p h w u j)
    (primitiveJets P p h w u k) = _
  by_cases hui : p u i = 0
  · by_cases huj : p u j = 0
    · by_cases huk : p u k = 0
      · simp [primitiveJets, jets, centre, stable, direct, pack, hui, huj, huk, H.off_flux hi hx hui,
          H.off_flux hj hy huj, H.off_flux hk hz huk]
        ring
      rw [H.flux_other hk (Ne.symm hbd) huk y,
        null_centre₂ (H.null_other hk hj (Ne.symm hbd) huk) rfl]
      ring
    rw [H.flux_other hj (Ne.symm hab) huj x,
      null_centre₁ (H.null_other hj hi (Ne.symm hab) huj) rfl]
    ring
  rw [H.flux_other hi hab hui y, null_centre₂ (H.null_other hi hj hab hui) rfl]
  ring

theorem Primitives.mixed_identity (H : Primitives p tag P h w)
    (hc : cubes c p = 0) (hp : Balanced θ p)
    {i j k : α} {a b d : γ} {x y z : Vec}
    (hi : tag i = some a) (hj : tag j = some b) (hk : tag k = some d)
    (hab : a ≠ b) (hbd : b ≠ d)
    (hx : DualRow θ P a i x) (hy : DualRow θ P b j y) (hz : DualRow θ P d k z) :
    6 * target c p (variation P p h) (variation P p w) 0 i j k =
      -(vol x y z * detSum c (flux θ p (h a)) (flux θ p (h b)) (flux θ p (h d))) := by
  rw [H.mixed_moment hi hj hk hab hbd hx hy hz, mul_neg,
    (moment_alternates hc hp (H.edge_weight hab d) (H.edge_weight hbd a)).identity]

end TensorFrontiers.TR10.Cubic.Upper
