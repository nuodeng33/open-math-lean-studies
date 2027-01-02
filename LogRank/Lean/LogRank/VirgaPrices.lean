module

public import LogRank.VirgaSlots

/-! For every moving marker use either the trajectory bound or the absolute rank test, on one and the same choice. -/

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

variable {e D : ℝ}

def cash (h j l : ℕ) (e ξ b κ₀ κ₁ s : ℝ) :=
  Nimbus.fee h j l e ξ b (amp 1 κ₀ s) (amp 2 κ₁ s)

def markerCap (T : Type) [Fintype T] (h N : ℕ) (t e b κ₁ s X : ℝ) :=
  bill T h N t e b (amp 2 κ₁ s) X

theorem priced_min
    (hz : Nimbus.Joint K d ρ ε δ α g u P N₀ j e b
      (radii 1 κ₀ times) (radii 2 κ₁ times) old F z a)
    (ho : Fits (kernel u) (ridge (radii 1 κ₀ times)) old)
    (hb : 0 < b) (hx : 0 < e) (he : e ≤ 1)
    (hg : g (Jet.empty Z h) = 0) (hi₀ : Jade.Input m k α η ξ g P)
    (hl : Jade.Active h l ε η)
    (h₀ : 0 < κ₀) (h₁ : 0 < κ₁)
    (hm : κ₀^2 * Angle.mass (kernel u) ≤ 1) (hn : κ₁^2 * (b^2*8) ≤ 1)
    (ht : t ≤ bandTime (N+1)) (ht' : Iris.tail N t ≤ 1) (i : T) (hi : t ≤ times i)
    (x : Coef Z h) (x₀ : en x ≤ 1) (x₁ : Arc.G u N₀ j *ᵥ x = x) :
    let B := slab atom z a
    marker B κ₀ κ₁ N u g α t (x-F i *ᵥ x) ≤
      markerCap T h N t e b κ₁ (times i) (min (rel B κ₀ κ₁ N u g α e (times i))
        (cash h j l e ξ b κ₀ κ₁ (times i))) := by
  intro B
  have hB : κ₁^2 * Angle.mass B ≤ 1 :=
    (mul_le_mul_of_nonneg_left hz.chosen.trace (sq_nonneg _)).trans hn
  have hr : (√(h:ℝ)*α)^2 = h*α^2 := by rw [mul_pow,sq_sqrt (by positivity)]
  apply priced hz.chosen ho hb hx he hi₀.damped hi₀.one h₀ h₁ ht ht' i hi _ x x₀ x₁
  refine le_min ?_ (hz.absolute m k η ξ l hi₀ hl i).1
  exact clock_score (A := kernel u) (B := B) (s := times i) (ho i) (hz.chosen.filters i)
    h₀ h₁ hm hB hg hr hi₀.one N e

end LogRank.Virga
