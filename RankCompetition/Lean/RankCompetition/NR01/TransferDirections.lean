module

public import RankCompetition.NR01.TransferCorners

/-! Recover projected differences from the two incident rows. In a
pair of ternary rows of the mask table this forces the three transverse
chords to pass through one projective point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open Odd.Gon

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)} {x y : Fin n}

lemma projected_form (hn : 3 ≤ n) (x : Fin n) (a b : ℝ) :
    ∃ l t : ℝ, ∀ y,
      (a*cos (ray y)+b*sin (ray y)) - (a*cos (ray x)+b*sin (ray x)) =
        l * slack n (before x) y + t * slack n x y := by
  let f := fun i : Fin n => a*cos (ray i)+b*sin (ray i)
  let g := b*cos (ray x)-a*sin (ray x)
  let c := cos (theta n)
  let s := sin (theta n)
  have hc : 0 < c := Odd.Gon.cos_pos hn
  have hs : 0 < s := Odd.Gon.sin_pos hn
  refine ⟨(-f x/c+g/s)/2,(-f x/c-g/s)/2,fun y => ?_⟩
  change f y - f x = _
  rw [(incident_angles x y).1,(incident_angles x y).2,cos_add,
    cos_sub (ray y - ray x) (theta n)]
  have hz : f y = f x * cos (ray y-ray x) + g * sin (ray y-ray x) := by
    unfold f g
    rw [cos_sub,sin_sub]
    linear_combination -(a*cos (ray y)+b*sin (ray y)) * Real.sin_sq_add_cos_sq (ray x)
  rw [hz]
  unfold c s at *
  field_simp
  ring

lemma Masks.real_direction (hm : Masks u v A) (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) (x : Fin n) (a b : ℝ) :
    ∃ d : Fin r → ℝ, ∀ y T, A x \ A y ⊆ T →
      (a*cos (ray y)+b*sin (ray y)) - (a*cos (ray x)+b*sin (ray x)) =
        ∑ k ∈ T, d k * v k y := by
  obtain ⟨l,t,h⟩ := projected_form hn x a b
  refine ⟨fun k => l*u (before x) k+t*u x k,?_⟩
  intro y T hT
  rw [h y, hm.restricted he hT _ (.inl rfl), hm.restricted he hT _ (.inr rfl)]
  simp only [mul_sum,add_mul,sum_add_distrib,mul_assoc]

lemma Masks.direction (hm : Masks u v A) (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) (x : Fin n) :
    ∃ d : Fin r → ℂ, ∀ y T, A x \ A y ⊆ T →
      root y - root x = ∑ k ∈ T, (v k y : ℂ) * d k := by
  obtain ⟨a,ha⟩ := hm.real_direction hn he x 1 0
  obtain ⟨b,hb⟩ := hm.real_direction hn he x 0 1
  refine ⟨fun k => ⟨a k,b k⟩,?_⟩
  intro y T hT
  apply Complex.ext
  · simpa [Complex.re_sum,mul_comm] using ha y T hT
  simpa [Complex.im_sum,mul_comm] using hb y T hT

lemma Masks.live (hm : Masks u v A) (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {a : Fin r} (h : A x \ A y ⊆ {a}) (hne : x ≠ y) : v a y ≠ 0 := by
  obtain ⟨d,hd⟩ := hm.direction hn he x
  intro hz
  have e := hd y _ h
  rw [sum_singleton,hz,Complex.ofReal_zero,zero_mul,sub_eq_zero] at e
  exact hne (root_inj _ e.symm)

def Pencil (A : Fin n → Finset (Fin r)) (p q : Fin 3 → Fin n) (a b : Fin r) :=
  a ≠ b ∧ ∀ i, A (p i) \ A (q i) ⊆ {a} ∧
    A (p i) \ A (p 0) ⊆ {b} ∧ A (p i) \ A (q 0) ⊆ {a,b}

variable {p q : Fin 3 → Fin n} {a b : Fin r}

lemma Masks.pencil (hm : Masks u v A) (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hp : Function.Injective p) (hd : ∀ i, p i ≠ q i) (h : Pencil A p q a b) :
    ∃ t : ℝ, ∀ i, ∃ k : ℝ, root (q 0) - t • root (p 0) =
      (1-t) • root (p i) + k • (root (q i)-root (p i)) := by
  have hb := hm.live hn he (h.2 1).2.1 (hp.ne (by decide : (1 : Fin 3) ≠ 0))
  refine ⟨v b (q 0) / v b (p 0),fun i => ?_⟩
  have ha := hm.live hn he (h.2 i).1 (hd i)
  obtain ⟨d,hd⟩ := hm.direction hn he (p i)
  have h₁ := hd _ _ (h.2 i).1
  have h₂ := hd _ _ (h.2 i).2.1
  have h₃ := hd _ _ (h.2 i).2.2
  rw [sum_singleton] at h₁ h₂
  rw [sum_pair h.1] at h₃
  have e₁ : (v a (q 0) / v a (q i) : ℝ) • (root (q i)-root (p i)) =
      (v a (q 0) : ℂ) * d a := by
    rw [h₁,Complex.real_smul,Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast ha)]
  have e₂ : (v b (q 0) / v b (p 0) : ℝ) • (root (p 0)-root (p i)) =
      (v b (q 0) : ℂ) * d b := by
    rw [h₂,Complex.real_smul,Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hb)]
  refine ⟨v a (q 0) / v a (q i),?_⟩
  rw [e₁,sub_smul,one_smul]
  rw [smul_sub] at e₂
  linear_combination h₃ - e₂

end RankCompetition.NR01.Transfer
