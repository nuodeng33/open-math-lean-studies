module

public import LogRank.BeaconRun
public import LogRank.Mantle
public import LogRank.Torch

/-! From pointwise Gaussian separation at the marked cells to one exact monochromatic rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Beacon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Compression
variable {X Y Z I : Type} {H j k u d m q r : ℕ} {n a b t : ℝ}
variable [Fintype I] {A D : Matrix I I ℝ}

open Angle
variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y]
  {f : X → Y → Bool} {P : X → Finset Y} {w : Bool} {z : X → Z → ℝ}
  {h : ℕ} {c : ℝ}

theorem decay (hH : 16 ≤ H) (ha : (2:ℝ)^(34*H)*a ≤ ((↑(2^H:ℕ)):ℝ)^4) :
    a ≤ 1/((↑(2^H:ℕ)):ℝ)^30 := by
  have h₀ : 1 ≤ H := by omega
  push_cast at ha ⊢
  rw [le_div_iff₀ (by positivity),← pow_mul,mul_comm]
  rw [Nat.mul_comm, pow_mul,show 34 = 4+30 by decide,pow_add,mul_assoc] at ha
  rw [pow_mul]
  exact le_of_mul_le_mul_left (ha.trans_eq (mul_one _).symm) (by positivity)

theorem one (hH : 16 ≤ H) (hr : r+1 ≤ 2^H) (hf : (commMatrix f).rank ≤ r)
    (ht : 0 ≤ t) (hc : 1 ≤ 4*c)
    (hp : ∀ x, Fintype.card Y ≤ 2^q * (P x).card)
    (hm : ∀ x, ∀ y ∈ P x, f x y = w ∧
      Separates (kernel t z) x (fun i => signedBit (f i y)) c)
    (hd : 0 < d)
    (hz : ∀ i, 8 * (2^22 * (H:ℝ) * (((34*H:ℕ):ℝ)*t+1)) * (en (z i)+1) ≤ d)
    (hw : 4*(Fintype.card Z+2^H+1)^d ≤ 2^h) :
    ∃ A : Finset X, ∃ B : Finset Y, Fintype.card X ≤ 2^(4*(10*H)*(1+h+q))*A.card ∧
      Fintype.card Y ≤ 2^(4*(10*H)*(1+q))*B.card ∧ ∀ x ∈ A, ∀ y ∈ B, f x y = w := by
  let n : ℝ := ↑(2^H:ℕ)
  have hn : Size H n := ⟨hH,by simp [n]⟩
  have hn' : 2 ≤ 2^H := by exact_mod_cast (show 2 ≤ (↑(2^H:ℕ):ℝ) from hn.two)
  obtain ⟨I,inst,F,V,z',hi,he,hv,hrd,hf'⟩ := Torch.start hf hn' hr ht hc hm
  let b := ((34*H:ℕ):ℝ)*t+1
  have hb : 1 ≤ b := le_add_of_nonneg_left (by positivity)
  have h₀ := hn.pos
  have hfit (a : ℝ) (ha : b ≤ a) : ∃ A, Fit z' a F A ∧
      (∀ x, (bill z' a A x).trace ≤ n^4) ∧
      ∀ x y, y ∈ P x → V y ⬝ᵥ bill z' a A x *ᵥ V y ≤ 1/n^30 := by
    obtain ⟨A,hA,hb',hd'⟩ := hf' (34*H) a ha
    exact ⟨A,hA,hb',fun x y hy => decay hH (hd' x y hy)⟩
  obtain ⟨G,t',hg,hh,hm',hc',ht',hb',hpay⟩ :=
    Mantle.endpoint hH hn.value hb (by positivity) hfit
  refine run hn (Nat.cast_le.mpr hi) hg hh hm' hpay ht' hd ?_ ?_ hp hv hc' hrd
  · intro i
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 8)) (he i)
      (en_nn _) (by positivity)).trans (hz i)
  rw [Fintype.card_sum]
  exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)).trans hw

end LogRank.Beacon
