module

public import LogRank.VirgaContinuous

/-! Bounds from the real moving field, with admission decided on the common finite grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

def rel (A : Matrix (Key Z h) I ℝ) (κ₀ κ₁ : ℝ) (N : ℕ) (u g : Coef Z h) (α e t : ℝ) :=
  e + ∑ i ∈ range (N+2), (h*(2^16 * exp (-2 * max (bandTime i - t) 0))) *
    (4^h*(2^(15*h)*sqMean h (path A κ₀ κ₁ N u (bandTime i) α g)))

def marker (A : Matrix (Key Z h) I ℝ) (κ₀ κ₁ : ℝ) (N : ℕ) (u g : Coef Z h)
    (α t : ℝ) (x : Coef Z h) :=
  let l := schedule (kernel u) A κ₀ κ₁ N
  (√(h:ℝ)*α)^2 * sqMean h (slot g (√(h:ℝ)*α) (Q u) (AxisFlow.axes A)
    (weights N l t) (tones l t) x)

def bill (T : Type) [Fintype T] (h N : ℕ) (t e b R E : ℝ) :=
  2^(15*h) * (5^h * (4 * budget T h e * (R^2)⁻¹ * E / b^2) +
      h*Iris.tail N t * (h * (2*5+1)^h * exp (2*(h:ℝ))))

def radii (a : ℕ) (κ : ℝ) (times : T → ℝ) (i : T) := amp a κ (times i)

theorem priced {e D : ℝ}
    (hz : Selected u g P α ε N₀ j e (b^2) (ridge (radii 2 κ₁ times)) old F z a)
    (ho : Fits (kernel u) (ridge (radii 1 κ₀ times)) old)
    (hb : 0 < b) (hx : 0 < e) (he : e ≤ 1)
    (hcap : en (dilate ((h:ℝ)*α) g) ≤ 1) (hl : 1 ≤ α)
    (h₀ : 0 < κ₀) (h₁ : 0 < κ₁) (ht : t ≤ bandTime (N+1)) (ht' : Iris.tail N t ≤ 1)
    (i : T) (hi : t ≤ times i)
    (hp : Mica.score h e (physicalPacket (√(h:ℝ)*α) g) (old i + F i) ≤ D)
    (x : Coef Z h) (x₀ : en x ≤ 1) (x₁ : Arc.G u N₀ j *ᵥ x = x) :
    marker (slab atom z a) κ₀ κ₁ N u g α t (x-F i *ᵥ x) ≤
      bill T h N t e b (amp 2 κ₁ (times i)) D := by
  apply (selected_clock hz ho.fixed i (sq_pos_of_pos hb)
    (s := times i) (ho i) (hz.filters i) h₀ h₁ ht hi ht' hl hcap x x₀ x₁).trans
  unfold bill
  simp only [ridge,radii]
  have hq := budget_pos T h hx he
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by positivity)) (sq_nonneg _)) (by positivity)

end LogRank.Virga
