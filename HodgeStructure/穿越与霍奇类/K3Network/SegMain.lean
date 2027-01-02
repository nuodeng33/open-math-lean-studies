import SegPair

namespace KSSegre
variable {R K : Type} [CommRing R] [CommRing K]

theorem centerPair (f : R →+* K) (N j : R) (hN : f N=1) (hj : f j=1) (m : ℕ) :
    f (mulPow N j (m+1)).1 = (2:K)^m ∧
    f (mulPow N j (m+1)).2 = (2:K)^m := by
  induction m with
  | zero => simp [mulPow,hN]
  | succ m ih =>
    rw [mulPow]
    simp only [map_add,map_mul,hN,hj,ih.1,ih.2,one_mul]
    constructor <;> ring

theorem centerForm (f : R →+* K) (X Y D k l c a : R)
    (hX : f X=0) (hY : f Y=0) (ha : f a=0) (hl : f l=0) (m : ℕ) :
    f (1+base X Y D k l c a m)=1 := by
  simp [base,hX,hY,ha,hl]

theorem closed (f : R →+* K) (X Y k c u i : R)
    (hX : f X=0) (hY : f Y=0) (hk : f k=0)
    (hi : i^2 = -1) (m : ℕ) :
    f (firstRoot X Y k c u i (m+1)) = f (cOne X Y k u (m+1)) ∧
    f (cOne X Y k u (m+1))=(2:K)^m := by
  have hj : f (bracket X Y u)=1 := by simp [bracket,hX,hY]
  have hN : f (1+k*u)=1 := by simp [hk]
  obtain ⟨ha,hb⟩ := centerPair f _ _ hN hj m
  have hfi : (f i)^2 = -1 := by simpa using congrArg f hi
  refine ⟨?_,ha⟩
  simp [firstRoot,reader,cOne,cTwo,hj,hX,ha,hb]
  linear_combination -(2:K)^m*hfi

theorem oriented (f : R →+* K) (X Y D k l c u i a : R) (m : ℕ)
    (hi : i^2 = -1) (hX : X = D+k) (hY : Y = D-k)
    (h₁ : f X=0) (h₂ : f Y=0) (h₃ : f a=0) (hk : f k=0) (hl : f l=0)
    (hr : c*l*cOne X Y k u (m+1) = i*u^(m+1)) :
    Table f X Y a (1+base X Y D k l c a (m+1)) ((2:R)^m) := by
  obtain ⟨r,h⟩ := correction X Y D k l c u i a (m+1) hi hX hY hr
  obtain ⟨hs,hg⟩ := closed f X Y k c u i h₁ h₂ hk hi m
  have hF := centerForm f X Y D k l c a h₁ h₂ h₃ hl (m+1)
  have H := finish f X Y a _ u _ r _ h₁ h₂ h₃ hF hs h
  simpa only [Table,hg,map_pow,map_ofNat] using H

end KSSegre
