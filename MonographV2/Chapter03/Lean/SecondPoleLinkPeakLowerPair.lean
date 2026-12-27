import SecondPoleLinkPeakLowerFront

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 740000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {R : Type} [CommRing R] [IsLocalRing R]
  (v : Valuation K Γ) (i : R→+*K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a,i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hv in
omit [IsLocalRing R] in
theorem small_lift (a : R) {b : K} (k : v b<1) : v (i a*b)<1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((hv _).mp ⟨a,rfl⟩)).trans_lt k


variable [CharZero K] [CharZero (IsLocalRing.ResidueField R)]
include hi hv in
theorem fourth (μ A B t c f g s r e y o H W : K)
    (p q F G S D E P : R)
    (am : A≠0) (bm : B≠0) (tn : t≠0) (cn : c≠0) (mn : μ≠0)
    (ep : i p=t/c/μ) (eq : i q=c/t^2/μ)
    (ef : i F=μ*f/A) (eg : i G=μ*g/B)
    (es : i S=μ*(c/t^2)*s/A) (ed : i D=μ*(c/t^2)*r/B)
    (ee : i E=μ*(3*e)/A/B) (em : i P=μ*(-y/8)*A^2/B)
    (e0 : o-t*H+s*e*W-c*e+2*s*r=0)
    (bo : v (μ^4*(o-1/216*y*f^3))<v A*v B)
    (bh : v (μ^2*(3*H-2*f*g))<v A*v B)
    (bw : v (μ*A*W)<1) :
    -ρ E*ρ q/3-2*ρ p*ρ q*ρ F*ρ G/3+
      2*ρ p^2*ρ S*ρ D-ρ p^2*ρ q^2*ρ F^3*ρ P/27=0 := by
  let a := -9*E*q-18*p*q*F*G+54*p^2*S*D-p^2*q^2*F^3*P
  have pos := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero am bm))
  have h₀ : v (μ^4*(o-1/216*y*f^3)/(A*B))<1 := by
    rw [map_div₀,div_lt_one₀ pos,map_mul v A B]
    exact bo
  have h₁ : v (μ^2*(3*H-2*f*g)/(A*B))<1 := by
    rw [map_div₀,div_lt_one₀ pos,map_mul v A B]
    exact bh
  have w : i a=i (-27*p^2*q^2)*(μ^4*(o-1/216*y*f^3)/(A*B))+
      i (9*p*q)*(μ^2*(3*H-2*f*g)/(A*B))-i (9*p^2*q*S*E)*(μ*A*W) := by
    unfold a
    simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat,ep,eq,ef,eg,es,ed,ee,em]
    linear_combination (norm := (field_simp;ring)) 27/(t^2*A*B)*e0
  have ha : ρ a=0 := by
    apply strict_zero v i hi hv
    rw [w]
    exact v.map_sub_lt (v.map_add_lt (small_lift v i hv _ h₀) (small_lift v i hv _ h₁))
      (small_lift v i hv _ bw)
  unfold a at ha
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat] at ha
  linear_combination ha/27

#print axioms small_lift
#print axioms fourth
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 740000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {R : Type} [CommRing R] [IsLocalRing R]
  (v : Valuation K Γ) (i : R→+*K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a,i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

variable [CharZero K] [CharZero (IsLocalRing.ResidueField R)]

include hi hv in
omit [CharZero K] [CharZero (IsLocalRing.ResidueField R)] in
theorem pure_even (μ A t c f s o W H K₀ : K)
    (p q F S : R) (an : A≠0) (tn : t≠0) (cn : c≠0) (_mn : μ≠0)
    (ep : i p=t/c/μ) (eq : i q=c/t^2/μ) (ef : i F=μ*f/A) (es : i S=μ*(c/t^2)*s/A)
    (e : o-t^2*f+2*c*s-W*s^2-s*H-t*K₀=0)
    (bo : v (μ^5*o)<v A) (bw : v (μ*A*W)<1) (bh : v (μ^3*H)<1)
    (bk : v (μ^3*K₀)<v A) :
    -ρ F+2*ρ S=0 := by
  have pos := pos_of_ne_zero ((_root_.map_ne_zero v).mpr an)
  have ho : v (μ^5*o/A)<1 := by rwa [map_div₀,div_lt_one₀ pos]
  have hk : v (μ^3*K₀/A)<1 := by rwa [map_div₀,div_lt_one₀ pos]
  have linear : i (-F+2*S)=i (-p^2*q^2)*(μ^5*o/A)+i (p^2*S^2)*(μ*A*W)+
      i (p^2*q*S)*(μ^3*H)+i (p*q)*(μ^3*K₀/A) := by
    simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,ep,eq,ef,es]
    linear_combination (norm := (field_simp;ring)) μ/(t^2*A)*e
  have z : ρ (-F+2*S)=0 := by
    apply strict_zero v i hi hv
    rw [linear]
    exact v.map_add_lt (v.map_add_lt
      (v.map_add_lt (small_lift v i hv _ ho) (small_lift v i hv _ bw))
      (small_lift v i hv _ bh)) (small_lift v i hv _ hk)
  rwa [map_add,map_neg,map_mul,map_ofNat] at z

include hi hv in
theorem pure_odd (μ A B t c f g s r e y o H V W L Z K₀ : K)
    (p q β F G S D E P J : R)
    (am : A≠0) (bm : B≠0) (tn : t≠0) (cn : c≠0) (_mn : μ≠0)
    (ep : i p=t/c/μ) (eq : i q=c/t^2/μ)
    (ef : i F=μ*f/A) (eg : i G=μ*g/B)
    (es : i S=μ*(c/t^2)*s/A) (ed : i D=μ*(c/t^2)*r/B)
    (ee : i E=μ*(3*e)/A/B) (em : i P=μ*(-y/8)*A^2/B)
    (ej : i J=μ^2*H/(A*B))
    (row : o-t^2*g+c*(2*r-V*e)-(3*(i β*B)+y/8)*s^2+2*V*s*r-
      s*(H-e*L)-r*Z+t*(-K₀-W*H+e*f)=0)
    (bo : v (μ^5*o)<v B) (bv : v (μ*A*V)<1) (bw : v (μ*A*W)<1)
    (ba : v (μ*A^2)<1) (bl : v (μ*L)<1) (bz : v (μ^3*Z)<1)
    (bk : v (μ^3*(K₀-(-y/8)*f^2/3))<v B) :
    -ρ G+2*ρ D+ρ P*(-ρ p*ρ q*(ρ F)^2/3+(ρ p)^2*(ρ S)^2)=0 := by
  let a := 3*(-G+2*D)+P*(-p*q*F^2+3*p^2*S^2)
  have pos := pos_of_ne_zero ((_root_.map_ne_zero v).mpr bm)
  have ho : v (μ^5*o/B)<1 := by rwa [map_div₀,div_lt_one₀ pos]
  have hk : v (μ^3*(K₀-(-y/8)*f^2/3)/B)<1 := by rwa [map_div₀,div_lt_one₀ pos]
  have hw : v ((μ*A^2)*(μ*L))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le bl.le).trans_lt ba
  have y0 : i a=i (-3*p^2*q^2)*(μ^5*o/B)+i (q*E-6*p^2*S*D)*(μ*A*V)+
      i (9*p^2*β*S^2+3*p^2*q*S*J-p*q*E*F)*(μ*A^2)-
      i (p^2*q*S*E)*((μ*A^2)*(μ*L))+i (3*p^2*q*D)*(μ^3*Z)+
      i (3*p*q)*(μ^3*(K₀-(-y/8)*f^2/3)/B)+i (3*p*q*J)*(μ*A*W) := by
    unfold a
    simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,ep,eq,ef,eg,es,ed,ee,em,ej]
    linear_combination (norm := (field_simp;ring)) 3*μ/(t^2*B)*row
  have z : ρ a=0 := by
    apply strict_zero v i hi hv
    rw [y0]
    exact v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_sub_lt
      (v.map_add_lt (v.map_add_lt (small_lift v i hv _ ho)
        (small_lift v i hv _ bv)) (small_lift v i hv _ ba))
      (small_lift v i hv _ hw)) (small_lift v i hv _ bz))
      (small_lift v i hv _ hk)) (small_lift v i hv _ bw)
  unfold a at z
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat] at z
  linear_combination z/3

#print axioms pure_even
#print axioms pure_odd
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front




