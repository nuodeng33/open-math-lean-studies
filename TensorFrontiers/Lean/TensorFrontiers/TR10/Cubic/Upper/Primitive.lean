module

public import TensorFrontiers.TR10.Cubic.Upper.Frame

/-!
Finite primitive data. A coordinate either is ordinary or carries a component.
At an ordinary star one can use common primitives or a single active component.
Only differences at vertices of the incident tetrahedra are required.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type}

def mask (tag : α → Option γ) (a : γ) (p : κ → α → ℂ) (u : κ) (v : α) :=
  if tag v = some a then 0 else p u v

def SingleStar (p : κ → α → ℂ) (h w : γ → κ → α → ℂ) (i : α) (a : γ) : Prop :=
  ∀ u, p u i ≠ 0 → ∀ v, p u v ≠ 0 →
    w a u v = (h a u v)^2 / 2 ∧
    ∀ b, b ≠ a → h b u v = 0 ∧ w b u v = 0

variable [Fintype γ] [Fintype α]

/-- The affine changes of local first and second primitives on a star. -/
def CommonStar (p : κ → α → ℂ) (h w : γ → κ → α → ℂ) (i : α) : Prop :=
  ∃ (g z : γ → α → ℂ) (s d : κ → γ → ℂ), ∀ u, p u i ≠ 0 →
    (∑ a, d u a) = (∑ a, s u a)^2 / 2 ∧
    ∀ v, p u v ≠ 0 → ∀ a,
      h a u v = g a v + s u a ∧
      w a u v = z a v + (∑ b, s u b)*g a v + d u a

structure Primitives (p : κ → α → ℂ) (tag : α → Option γ)
    (P : γ → α → α → ℂ) (h w : γ → κ → α → ℂ) : Prop where
  outside : ∀ a i, tag i ≠ some a → ∀ v, P a i v = if v = i then 1 else 0
  killed : ∀ a i v, tag v = some a → P a i v = 0
  preserve : ∀ a u i, ∑ v, p u v * P a i v = p u i
  coherent : ∀ a, Coherent (mask tag a p) (h a)
  separate : ∀ u i j a b, tag i = some a → tag j = some b → a ≠ b →
    p u i ≠ 0 → p u j = 0
  special : ∀ i a, tag i = some a → SingleStar p h w i a
  ordinary : ∀ i, tag i = none → CommonStar p h w i ∨ ∃ a, SingleStar p h w i a

def variation (P : γ → α → α → ℂ) (p : κ → α → ℂ) (h : γ → κ → α → ℂ) :
    κ → α → ℂ := fun u i => ∑ a, ∑ v, p u v * (P a i v * h a u v)

def primitiveJets (P : γ → α → α → ℂ) (p : κ → α → ℂ)
    (h w : γ → κ → α → ℂ) :=
  jets p (variation P p h) (variation P p w) 0

variable {p : κ → α → ℂ} {tag : α → Option γ} {P : γ → α → α → ℂ}
  {h w : γ → κ → α → ℂ}

omit [Fintype γ] [Fintype α] in
theorem mask_cubes [Fintype κ] {c : κ → ℂ} (hp : cubes c p = 0)
    (tag : α → Option γ) (a : γ) : cubes c (mask tag a p) = 0 := by
  funext i j k
  have h0 : cubes c p i j k = 0 := congrFun (congrFun (congrFun hp i) j) k
  by_cases hi : tag i = some a
  · simp [cubes, tri, mask, hi]
  by_cases hj : tag j = some a
  · simp [cubes, tri, mask, hj]
  by_cases hk : tag k = some a
  · simp [cubes, tri, mask, hk]
  simpa [cubes, tri, mask, hi, hj, hk] using h0

theorem variation_single {i : α} {a : γ} (hs : SingleStar p h w i a) {u : κ} (hu : p u i ≠ 0) (j : α)
    (P : γ → α → α → ℂ) :
    variation P p h u j = (∑ v, p u v * (P a j v * h a u v)) ∧
    variation P p w u j = (∑ v, p u v * (P a j v * ((h a u v)^2/2))) := by
  unfold variation
  constructor
  · apply Fintype.sum_eq_single a
    intro b hb
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : p u v = 0
    · simp [hv]
    simp [((hs u hu v hv).2 b hb).1]
  · rw [Fintype.sum_eq_single a]
    · apply Finset.sum_congr rfl
      intro v _
      by_cases hv : p u v = 0
      · simp [hv]
      rw [(hs u hu v hv).1]
    · intro b hb
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : p u v = 0
      · simp [hv]
      simp [((hs u hu v hv).2 b hb).2]

theorem null_pack {x : Jet} (h₀ : x 0 = 0) (h₁ : x 1 = 0) (h₂ : x 2 = 0) :
    Null x := by
  intro n hn
  fin_cases n
  · exact h₀
  · exact h₁
  · exact h₂
  · exact False.elim (hn rfl)

theorem same_pack {x y : Jet} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2) :
    Same x y := by
  intro n hn
  fin_cases n
  · exact h₀
  · exact h₁
  · exact h₂
  · exact False.elim (hn rfl)

theorem Primitives.null_ordinary (H : Primitives p tag P h w) {i : α}
    (hi : tag i = none) {u : κ} (hu : p u i = 0) :
    Null (primitiveJets P p h w u i) := by
  have hr (a : γ) := H.outside a i (by simp [hi])
  apply null_pack
  · exact hu
  · simp [primitiveJets, jets, pack, variation, hr, hu]
  · simp [primitiveJets, jets, pack, variation, hr, hu]

theorem Primitives.null_other (H : Primitives p tag P h w) {i j : α} {a b : γ}
    (hi : tag i = some a) (hj : tag j = some b) (hd : a ≠ b) {u : κ} (hu : p u i ≠ 0) :
    Null (primitiveJets P p h w u j) := by
  have hz := H.separate u i j a b hi hj hd hu
  have hr := H.outside a j (by simp [hj,Ne.symm hd])
  obtain ⟨hs,ht⟩ := variation_single (H.special i a hi) hu j P
  apply null_pack
  · exact hz
  · change variation P p h u j = 0
    rw [hs]
    simp [hr,hz]
  · change variation P p w u j = 0
    rw [ht]
    simp [hr,hz]

end TensorFrontiers.TR10.Cubic.Upper
