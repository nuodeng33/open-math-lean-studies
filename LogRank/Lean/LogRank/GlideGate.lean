module

public import LogRank.CubeDictator
public import LogRank.BraidRead

/-! Four-point tests at the strict quarter threshold. The witness
realizing each test can depend on all four words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Glide

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {g : Y → Bool} {δ : ℝ}
variable {l : Fin t → X} {c : (Fin t → Bool) → ℝ}

open Literals

def AffineWords (c : (Fin t → Bool) → ℝ) :=
  ∀ x y z w, (∀ j, bit (x j)+bit (y j) = bit (z j)+bit (w j)) →
    c x+c y = c z+c w

def step (c : (Fin t → Bool) → ℝ) (b w : Fin t → Bool) := decide (1/2 < c w - c b)

theorem linear (z : Fin t → ℝ) : AffineWords (fun b => ∑ i, z i * bit (b i)) := by
  intro x y u v h
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_add,← mul_add,h]

theorem ordered {u m n : ℝ} {e g : Bool} (h : 1/2 < n-m)
    (h₀ : |bit e-(u+m)| < 1/4) (h₁ : |bit g-(u+n)| < 1/4) :
    e = false ∧ g = true := by
  rw [abs_lt] at h₀ h₁
  cases e <;> cases g <;> norm_num [bit] at h₀ h₁ ⊢ <;> linarith

theorem decode {u : ℝ} {b z : Fin t → Bool} {e : Bool}
    (h₀ : |bit false-(u+c b)| < 1/4) (he : |bit e-(u+c z)| < 1/4) :
    step c b z = e := by
  rw [abs_lt] at h₀ he
  cases e <;> norm_num [bit,step] at h₀ he ⊢ <;> linarith

theorem constant_side {u b z : ℝ} {e : Bool} (h : b ≤ z) (h' : z-b ≤ 1/2)
    (he : |bit e-(u+z)| < 1/4) : decide (0 < u + (b-1/4)) = e := by
  rw [abs_lt] at he
  cases e <;> norm_num [bit] at he ⊢ <;> linarith

theorem relation {u : ℝ} {x y z w : Fin t → Bool} (hc : AffineWords c)
    (e : (Fin t → Bool) → Bool) (he : ∀ j, bit (x j)+bit (y j) = bit (z j)+bit (w j))
    (hx : |bit (e x)-(u+c x)| < 1/4) (hy : |bit (e y)-(u+c y)| < 1/4)
    (hz : |bit (e z)-(u+c z)| < 1/4) (hw : |bit (e w)-(u+c w)| < 1/4) :
    bit (e x)+bit (e y) = bit (e z)+bit (e w) := by
  apply small_quad
  rw [abs_lt] at hx hy hz hw ⊢
  constructor <;> linarith only [hc _ _ _ _ he,hx,hy,hz,hw]

end LogRank.Glide
