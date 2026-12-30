module

public import LogRank.BeaconBudget
public import LogRank.ParcelStep

/-! Keep exact preimages of the marked columns through successive soft cuts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Beacon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Compression
variable {X Y Z I : Type} {H j k u d m q r : ℕ} {n a b t : ℝ}
variable [Fintype I] {A D : Matrix I I ℝ}

variable {G : X → Matrix I I ℝ} {P : X → Finset Y} {V : Y → I → ℝ}

def Reaches (V : Y → I → ℝ) (n : ℝ) (j : ℕ) (D : Matrix I I ℝ) (T : Finset Y) :=
  ∀ y ∈ T, ∃ w, D *ᵥ w = V y ∧ en w ≤ (n / 2 + (j:ℝ))^2

theorem init (hn : Size H n) [Fintype Y] (hv : ∀ y, en (V y) ≤ n) :
    Reaches V n 0 1 univ := by
  intro y _
  refine ⟨V y,one_mulVec _,(hv y).trans ?_⟩
  rw [Nat.cast_zero,add_zero]
  nlinarith only [hn.room.1]

theorem move_cost {v : I → ℝ} (hn : Size H n) (ha : A.PosSemidef)
    (ht : A.trace ≤ n^6) (hd : Angle.short D)
    (hv : v ⬝ᵥ A *ᵥ v ≤ n*(1/n^30)) :
    en ((tol n)⁻¹ • (Dᵀ *ᵥ (A *ᵥ v))) ≤ 1 := by
  have h₀ := hn.pos
  have hm : en (Dᵀ *ᵥ (A *ᵥ v)) ≤ en (A *ᵥ v) :=
    (Moment.Contractive.trans (show Moment.Contractive D from hd)) _
  have he := (hm.trans (quad ha v).2).trans
    (mul_le_mul ht (hv.trans hn.price) (Angle.form_pos ha v) (by positivity))
  rw [Square.en_factor]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
  rw [tol]
  have hh : 1 ≤ n^10 := one_le_pow₀ (by linarith only [hn.two])
  field_simp
  exact hh

theorem move (hn : Size H n) (hg : ∀ x, (G x).PosSemidef)
    (ht : ∀ x, (G x).trace ≤ n^6)
    (hm : ∀ x y, y ∈ P x → V y ⬝ᵥ G x *ᵥ V y ≤ n*(1/n^30))
    {D' : Matrix I I ℝ} {T : Finset Y} {x : X}
    (hd : Angle.short D)
    (he : ∀ w, D' *ᵥ (w + (tol n)⁻¹ •
      (Dᵀ *ᵥ (G x *ᵥ (D *ᵥ w)))) = D *ᵥ w)
    (hr : Reaches V n j D T) : Reaches V n (j+1) D' (T ∩ P x) := by
  intro y hy
  obtain ⟨hy,hx⟩ := mem_inter.mp hy
  obtain ⟨w,hw,hb⟩ := hr y hy
  refine ⟨_,(he w).trans hw,?_⟩
  rw [hw,Nat.cast_add,Nat.cast_one,← add_assoc]
  have h₀ := hn.pos
  exact blend (by positivity) hb (move_cost hn (hg x) (ht x) hd (hm x y hx))

end LogRank.Beacon
