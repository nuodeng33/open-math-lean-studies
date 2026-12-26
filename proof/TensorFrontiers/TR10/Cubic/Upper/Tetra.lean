module

public import TensorFrontiers.TR10.Cubic.Upper.Mixed
public import TensorFrontiers.TR10.Cubic.Upper.Extension

/-! The mixed entry is an alternating cup sum times a determinant of the three dual rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

def mix (M : Fin 3 → Vec) (x : Vec) : Vec :=
  fun j => ∑ i, x i * M i j

theorem vol_det (M : Fin 3 → Vec) :
    vol (M 0) (M 1) (M 2) = (Matrix.of M).det := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  unfold vol
  ring

theorem vol_mix (M : Fin 3 → Vec) (x y z : Vec) :
    vol (mix M x) (mix M y) (mix M z) = vol x y z * vol (M 0) (M 1) (M 2) := by
  let A : Fin 3 → Vec := ![x,y,z]
  let B : Fin 3 → Vec := fun i => mix M (A i)
  have he : Matrix.of B = Matrix.of A * Matrix.of M := by
    ext i j
    simp [B, mix, Matrix.mul_apply]
  change vol (B 0) (B 1) (B 2) = vol (A 0) (A 1) (A 2) * vol (M 0) (M 1) (M 2)
  rw [vol_det B, vol_det A, vol_det M, he, Matrix.det_mul]

variable {α κ γ : Type} {θ : α → Vec} {p : κ → α → ℂ} {c : κ → ℂ}
    {faces : κ → Fin 4 → α}

/-- The four labels are in oriented order. The last equality is the circuit
weight formula, writing the first coordinate as the opposite minor. -/
structure Oriented (θ : α → Vec) (faces : κ → Fin 4 → α)
    (p : κ → α → ℂ) (c : κ → ℂ) : Prop where
  distinct : ∀ t, Function.Injective (faces t)
  support : ∀ t v, v ∉ Set.range (faces t) → p t v = 0
  weight : ∀ t, c t * (p t (faces t 1) * p t (faces t 2) * p t (faces t 3) *
      vol (θ (faces t 1)) (θ (faces t 2)) (θ (faces t 3))) = 1

def diff (faces : κ → Fin 4 → α) (f : κ → α → ℂ) (u : κ) : Vec :=
  fun i => f u (faces u i.succ) - f u (faces u 0)

def triad (θ : α → Vec) (faces : κ → Fin 4 → α) (p : κ → α → ℂ) (u : κ) :
    Fin 3 → Vec := fun i j => p u (faces u i.succ) * θ (faces u i.succ) j

theorem Oriented.volume (o : Oriented θ faces p c) (u : κ) :
    let M := triad θ faces p u
    c u * vol (M 0) (M 1) (M 2) = 1 := by
  rw [← o.weight u]
  dsimp [vol,triad]
  ring

variable [Fintype α]

theorem Oriented.flux_eq (o : Oriented θ faces p c) (hb : Balanced θ p)
    (f : κ → α → ℂ) (u : κ) :
    flux θ p f u = mix (triad θ faces p u) (diff faces f u) := by
  funext i
  unfold flux
  calc
    _ = ∑ v, p u v * θ v i * (f u v - f u (faces u 0)) := by
      rw [← sub_zero (∑ v, p u v * θ v i * f u v)]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hb u i, zero_mul]
    _ = ∑ j, p u (faces u j) * θ (faces u j) i *
        (f u (faces u j) - f u (faces u 0)) := by
      symm
      apply Fintype.sum_of_injective (faces u) (o.distinct u)
      · intro v hv
        rw [o.support u v hv]
        simp
      intro j
      rfl
    _ = _ := by
      rw [Fin.sum_univ_succ]
      simp only [sub_self,mul_zero,zero_add]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

variable [Fintype κ]

def cupSum (faces : κ → Fin 4 → α) (f g h : κ → α → ℂ) : ℂ :=
  ∑ u, vol (diff faces f u) (diff faces g u) (diff faces h u)

theorem Oriented.cup (o : Oriented θ faces p c) (hb : Balanced θ p)
    (f g h : κ → α → ℂ) :
    detSum c (flux θ p f) (flux θ p g) (flux θ p h) = cupSum faces f g h := by
  apply Finset.sum_congr rfl
  intro u _
  rw [o.flux_eq hb, o.flux_eq hb, o.flux_eq hb, vol_mix,
    mul_left_comm, o.volume u, mul_one]

variable [Fintype γ] {tag : α → Option γ} {P : γ → α → α → ℂ}
    {h w : γ → κ → α → ℂ}

theorem Primitives.mixed_cup (H : Primitives p tag P h w)
    (hc : cubes c p = 0) (hp : Balanced θ p) (o : Oriented θ faces p c)
    {i j k : α} {a b d : γ} {x y z : Vec}
    (hi : tag i = some a) (hj : tag j = some b) (hk : tag k = some d)
    (hab : a ≠ b) (hbd : b ≠ d)
    (hx : DualRow θ P a i x) (hy : DualRow θ P b j y) (hz : DualRow θ P d k z) :
    6 * core c p (variation P p h) (variation P p w) i j k =
      -(vol x y z * cupSum faces (h a) (h b) (h d)) := by
  unfold core
  rw [H.mixed_identity hc hp hi hj hk hab hbd hx hy hz, o.cup hp]

theorem Primitives.mixed_ne (H : Primitives p tag P h w)
    (hc : cubes c p = 0) (hp : Balanced θ p) (o : Oriented θ faces p c)
    {i j k : α} {a b d : γ} {x y z : Vec}
    (hi : tag i = some a) (hj : tag j = some b) (hk : tag k = some d)
    (hab : a ≠ b) (hbd : b ≠ d)
    (hx : DualRow θ P a i x) (hy : DualRow θ P b j y) (hz : DualRow θ P d k z)
    (hv : vol x y z ≠ 0) (hs : cupSum faces (h a) (h b) (h d) ≠ 0) :
    core c p (variation P p h) (variation P p w) i j k ≠ 0 := by
  intro he
  have ha := H.mixed_cup hc hp o hi hj hk hab hbd hx hy hz
  rw [he,mul_zero] at ha
  exact neg_ne_zero.mpr (mul_ne_zero hv hs) ha.symm

end TensorFrontiers.TR10.Cubic.Upper
