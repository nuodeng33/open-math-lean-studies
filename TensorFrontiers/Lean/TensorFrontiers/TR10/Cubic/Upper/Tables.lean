module

public import TensorFrontiers.TR10.Cubic.Upper.Period

/-!
Finite edge and incidence identities suffice for the primitive criterion.
The midpoint rule is the primitive of the alternating cup product on a simplex.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type}

def projector (θ : α → Vec) (duals : α → Vec) (tag : α → Option γ)
    (a : γ) (i v : α) : ℂ :=
  (if v = i then 1 else 0) - (if tag i = some a then eval (duals i) (θ v) else 0)

structure Paired (θ duals : α → Vec) (tag : α → Option γ) : Prop where
  dual : ∀ a i v, tag i = some a → tag v = some a →
    eval (duals i) (θ v) = if v = i then 1 else 0

variable [Fintype γ]

/-- Input maps f and b are the oriented primary edge cocycles and the
secondary edge primitives. Only their restrictions to incident edges
are used. Values of h and w at absent vertices are immaterial. -/
structure Tables (p : κ → α → ℂ) (tag : α → Option γ)
    (h w : γ → κ → α → ℂ) (f b : γ → α → α → ℂ) : Prop where
  diff : ∀ a u i j, p u i ≠ 0 → p u j ≠ 0 → tag i ≠ some a → tag j ≠ some a →
    h a u j - h a u i = f a i j
  midpoint : ∀ a u i j, p u i ≠ 0 → p u j ≠ 0 → tag i = none → tag j = none →
    w a u j - w a u i =
      ((∑ d, h d u i) + (∑ d, h d u j)) * f a i j / 2 - b a i j
  constant : ∀ u i, p u i ≠ 0 → tag i = none →
    (∑ a, w a u i) = (∑ a, h a u i)^2 / 2
  separate : ∀ u i j a d, tag i = some a → tag j = some d → a ≠ d →
    p u i ≠ 0 → p u j = 0
  collar : ∀ i a, (∃ u j, p u i ≠ 0 ∧ p u j ≠ 0 ∧ tag j = some a) →
    SingleStar p h w i a

variable {p : κ → α → ℂ} {tag : α → Option γ} {θ duals : α → Vec}
  {h w : γ → κ → α → ℂ} {f b : γ → α → α → ℂ}

theorem Tables.coherent (H : Tables p tag h w f b) (a : γ) :
    Coherent (mask tag a p) (h a) := by
  intro i j k
  refine ⟨f a k i, f a k j, ?_⟩
  intro u hi hj hk
  have m (v : α) (hv : mask tag a p u v ≠ 0) : p u v ≠ 0 ∧ tag v ≠ some a := by
    by_cases htv : tag v = some a
    · exact False.elim (hv (by simp [mask,htv]))
    exact ⟨by simpa [mask,htv] using hv,htv⟩
  obtain ⟨hki,htk⟩ := m k hk
  obtain ⟨hii,hti⟩ := m i hi
  obtain ⟨hji,htj⟩ := m j hj
  rw [← H.diff a u k i hki hii htk hti, ← H.diff a u k j hki hji htk htj]
  constructor <;> ring

theorem Tables.common (H : Tables p tag h w f b) {i : α} (hi : tag i = none)
    (hr : ∀ u, p u i ≠ 0 → ∀ v, p u v ≠ 0 → tag v = none) :
    CommonStar p h w i := by
  refine ⟨fun a v => f a i v, fun a v => (∑ d, f d i v)*f a i v/2 - b a i v,
    fun u a => h a u i, fun u a => w a u i, ?_⟩
  intro u hu
  refine ⟨H.constant u i hu hi, ?_⟩
  intro v hv a
  have htag := hr u hu v hv
  have he (d : γ) : h d u v - h d u i = f d i v :=
    H.diff d u i v hu hv (by simp [hi]) (by simp [htag])
  constructor
  · linear_combination he a
  have hs : (∑ d, f d i v) = (∑ d, h d u v) - ∑ d, h d u i := by
    simp only [← he, Finset.sum_sub_distrib]
  dsimp only
  rw [hs]
  linear_combination H.midpoint a u i v hu hv hi htag

theorem Tables.ordinary (H : Tables p tag h w f b) {i : α} (hi : tag i = none) :
    CommonStar p h w i ∨ ∃ a, SingleStar p h w i a := by
  by_cases he : ∃ a u j, p u i ≠ 0 ∧ p u j ≠ 0 ∧ tag j = some a
  · obtain ⟨a,hh⟩ := he
    exact Or.inr ⟨a,H.collar i a hh⟩
  left
  apply H.common hi
  intro u hu v hv
  cases heq : tag v with
  | none => rfl
  | some a => exact False.elim (he ⟨a,u,v,hu,hv,heq⟩)

variable [Fintype α]

theorem Tables.primitives (H : Tables p tag h w f b) (hd : Paired θ duals tag)
    (hp : Balanced θ p) : Primitives p tag (projector θ duals tag) h w := by
  refine ⟨?_,?_,?_,H.coherent,H.separate,?_,fun i hi => H.ordinary hi⟩
  · intro a i ht v
    simp [projector,ht]
  · intro a i v hv
    by_cases hi : tag i = some a
    · simp [projector,hi,hd.dual a i v hi hv]
    have hne : v ≠ i := fun hvi => hi (hvi ▸ hv)
    simp [projector,hi,hne]
  · intro a u i
    by_cases hi : tag i = some a
    · simp [projector,hi,mul_sub,Finset.sum_sub_distrib,hp.eval_zero]
    simp [projector,hi]
  intro i a hi u hu
  exact H.collar i a ⟨u,i,hu,hu,hi⟩ u hu

omit [Fintype α] [Fintype γ] in
theorem dualRow_projector {a : γ} {i : α} (hi : tag i = some a) :
    DualRow θ (projector θ duals tag) a i (duals i) := by
  intro v
  simp [projector,hi]

variable [Fintype κ] {c : κ → ℂ} {P : γ → α → α → ℂ}

theorem Primitives.variation_sym (H : Primitives p tag P h w) (hc : cubes c p = 0)
    (i j k : α) :
    tri c (variation P p h) p p i j k = tri c (variation P p h) p p k j i := by
  have he : HasModels α c (jets p (variation P p h) (variation P p w) 0) := H.models hc
  calc
    _ = tri c (variation P p h) p p i k j := Finset.sum_congr rfl fun _ _ => by ring
    _ = tri c p (variation P p h) p i k j := he.swap i k j
    _ = tri c (variation P p h) p p k i j :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype κ] in
theorem Primitives.variation_vanish (H : Primitives p tag P h w)
    {i j : α} {a d : γ} (hi : tag i = some a) (hj : tag j = some d) (had : a ≠ d)
    {u : κ} (hu : p u i ≠ 0) : variation P p h u j = 0 :=
  H.null_other hi hj had hu 1 (by decide)

theorem Primitives.readout (H : Primitives p tag P h w)
    {i j k : α} {a e d : γ} (hi : tag i = some a) (hj : tag j = some e)
    (hk : tag k = some d) (hae : a ≠ e) (hed : e ≠ d) :
    core c p (variation P p h) (variation P p w) i j k =
      ∑ u, c u * variation P p h u i * variation P p h u j * variation P p h u k := by
  unfold core target
  apply Finset.sum_congr rfl
  intro u _
  change c u * centre (primitiveJets P p h w u i) (primitiveJets P p h w u j)
    (primitiveJets P p h w u k) = _
  by_cases hui : p u i = 0
  · by_cases huj : p u j = 0
    · by_cases huk : p u k = 0
      · simp [primitiveJets, jets, pack, centre, stable, direct, hui, huj, huk]
        ring
      rw [null_centre₂ (H.null_other hk hj (Ne.symm hed) huk) rfl,
        H.variation_vanish hk hj (Ne.symm hed) huk]
      ring
    rw [null_centre₁ (H.null_other hj hi (Ne.symm hae) huj) rfl,
      H.variation_vanish hj hi (Ne.symm hae) huj]
    ring
  rw [null_centre₂ (H.null_other hi hj hae hui) rfl, H.variation_vanish hi hj hae hui]
  ring

end TensorFrontiers.TR10.Cubic.Upper
