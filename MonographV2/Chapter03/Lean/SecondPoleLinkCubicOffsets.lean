import SecondPoleLinkCubicLow
import SecondPoleLinkTenReadout
import SecondPoleLinkTenEstimate

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {R : Type} [CommRing R]

def cubicX (A B C G H I : R) :=
  15*(2*G-A)*(2*I-C)+A^2*(55*A+120*G)+G^2*(105*A-10*G)-24*B^2-72*B*H+16*H^2

def cubicY (A B C G H I n : R) :=
  15*(2*H-B)*(2*I-C)+A^2*(87*B+18*H)+A*G*(198*B+292*H)+G^2*(165*B-10*H)-(8*A+24*G)*n

variable [Nontrivial R]

theorem reciprocal_two_coefficients {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let R₂ := shiftR2 (Y/ₘT) V (wbar V W)
    let A := V.coeff 6
    let B := V.coeff 5
    let C := V.coeff 4
    let G := W.coeff 2
    let H := W.coeff 1
    let I := W.coeff 0
    8*(3*R₂.coeff 6-5*L.coeff 6)+(8*Y.coeff 26-7*top30 V W*Y.coeff 28)=
      -cubicX A B C G H I ∧
    24*(8*(3*R₂.coeff 5-5*L.coeff 5)+(8*Y.coeff 25-7*top29 V W*Y.coeff 28))=
      -24*cubicY A B C G H I (Y.coeff 27) := by
  let V := vOf Y T
  let W := wOf Y T
  obtain ⟨h₀,h₁,h₂⟩ := ten_readout hy ht hl
  obtain ⟨hR,hS⟩ := quadratic_slots hy ht hl
  dsimp only
  rw [hR,hS]
  constructor
  · unfold tenR tenX top30 top29 at h₁
    unfold cubicR cubicX top30
    linear_combination -h₁
  unfold tenS tenY top30 top29 at h₂
  unfold tenTop tenA tenB top30 top29 at h₀
  unfold cubicS cubicY top29
  linear_combination -(57*V.coeff 6-18*W.coeff 2)*h₀-8*h₂

#print axioms cubicX
#print axioms cubicY
#print axioms reciprocal_two_coefficients

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem cubic_linear_small (μ A B a b X Y C G H I n : K)
    (hu : v μ<1) (ha : 0<v a) (hb : 0<v b) (hB : 1≤v B)
    (h₁ : v μ*v A≤v a) (h₂ : v μ*v B≤v b)
    (hx : v X≤v A) (hx' : v X<1) (hy : v Y≤v B)
    (hg : v G≤v A) (hg' : v G<1) (hh : v H≤v B)
    (hc : v C≤1) (hi : v I≤1) (hn : v n≤1)
    (hα : v (2*G-X)≤v a) (hβ : v (2*H-Y)≤v b) :
    v μ*v (15*(2*G-X)*(2*I-C)+X^2*(55*X+120*G)+G^2*(105*X-10*G)) < v a ∧
    v μ*v (cubicY X Y C G H I n) < v b := by
  have nm (k : ℕ) (x : K) : v ((k:K)*x)≤v x := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le (smallNumber v k)
  have s (m j : Γ) (x y z : K) (hm : 0<m) (h : v μ*j≤m)
      (hxy : v x<1) (hz : v y≤j) (he : z=x*y) : v (μ*z)<m := by
    rw [he,map_mul,map_mul,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hz zero_le).trans h)
      zero_le).trans_lt (mul_lt_of_lt_one_left hm hxy)
  have l (m : Γ) (t : K) (hm : 0<m) (h : v t≤m) : v (μ*(15*t*(2*I-C)))<m := by
    rw [map_mul,map_mul]
    have h' : v (15*t)*v (2*I-C)≤m := (mul_le_of_le_one_right zero_le (v.map_sub_le ((nm 2 I).trans hi) hc)).trans
      ((nm 15 t).trans h)
    exact (mul_le_mul_of_nonneg_left h' zero_le).trans_lt (mul_lt_of_lt_one_left hm hu)
  have xx : v (X^2)<1 := by rw [pow_two,map_mul];exact (mul_le_of_le_one_left zero_le hx'.le).trans_lt hx'
  have xg : v (X*G)<1 := by rw [map_mul];exact (mul_le_of_le_one_left zero_le hx'.le).trans_lt hg'
  have gg : v (G^2)<1 := by rw [pow_two,map_mul];exact (mul_le_of_le_one_left zero_le hg'.le).trans_lt hg'
  have xb (k j : ℕ) : v ((k:K)*X+j*G)≤v A :=
    v.map_add_le ((nm k X).trans hx) ((nm j G).trans hg)
  have yb (k j : ℕ) : v ((k:K)*Y+j*H)≤v B :=
    v.map_add_le ((nm k Y).trans hy) ((nm j H).trans hh)
  have sm : v (8*X+24*G)<1 :=
    v.map_add_lt ((nm 8 X).trans_lt hx') ((nm 24 G).trans_lt hg')
  constructor
  · rw [←map_mul,mul_add,mul_add μ]
    exact v.map_add_lt (v.map_add_lt (l _ _ ha hα)
      (s _ _ _ _ _ ha h₁ xx (xb 55 120) rfl)) (s _ _ _ _ _ ha h₁ gg (v.map_sub_le ((nm 105 X).trans hx) ((nm 10 G).trans hg)) rfl)
  rw [←map_mul,cubicY,mul_sub,mul_add μ,mul_add μ,mul_add μ]
  exact v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (l _ _ hb hβ)
    (s _ _ _ _ _ hb h₂ xx (yb 87 18) rfl)) (s _ _ _ _ _ hb h₂ xg (yb 198 292) rfl))
    (s _ _ _ _ _ hb h₂ gg (v.map_sub_le ((nm 165 Y).trans hy) ((nm 10 H).trans hh)) rfl)) (s _ _ _ _ _ hb h₂ sm (hn.trans hB) rfl)

#print axioms cubic_linear_small

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
