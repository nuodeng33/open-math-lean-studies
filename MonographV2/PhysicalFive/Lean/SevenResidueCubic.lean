import SevenResidueCoeffs

/-! One place suffices for all three finite roots and the real cube scale. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
open Polynomial Set SevenActual
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

theorem cubic_integral {x : ℝ} {a b c : O}
    (h : x^3 + (a:ℝ)*x^2 + (b:ℝ)*x + (c:ℝ) = 0) : IsIntegral ℤ x := by
  apply isIntegral_trans (A:=O) x
  refine ⟨C 1 * X^3 + C a * X^2 + C b * X + C c,leadingCoeff_cubic one_ne_zero,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_one,one_mul]
  exact h

theorem cubic_red {x a b c : ℝ} {u v w : E} (ha : Red a u) (hb : Red b v) (hc : Red c w)
    (h : x^3 + a*x^2 + b*x + c = 0) : ∃ t, Red x t := by
  obtain ⟨p,A,na,pa,_⟩ := ha
  obtain ⟨q,B,nb,qb,_⟩ := hb
  obtain ⟨r,C,nc,rc,_⟩ := hc
  let s := A*B*C
  have ns : rho s ≠ 0 := by simpa only [s,map_mul] using mul_ne_zero (mul_ne_zero na nb) nc
  have hi : IsIntegral ℤ (x*(s:ℝ)) := by
    apply cubic_integral (a:=p*B*C) (b:=q*A*C*s) (c:=r*A*B*s^2)
    simp only [s,Subalgebra.coe_mul,Subalgebra.coe_pow,← pa,← qb,← rc]
    linear_combination ((A:ℝ)*B*C)^3*h
  let t : O := ⟨x*s,hi⟩
  exact ⟨rho t / rho s,t,s,ns,rfl,div_mul_cancel₀ _ ns⟩

theorem scale_split (u : E) : u^3-306 = (u-70)*(u-137)*(u-214) := by
  have hp : (421 : E) = 0 := CharP.cast_eq_zero E 421
  linear_combination (u^2-128*u+4874)*hp

theorem pos_split (u : E) :
    322+194*u+5*u^2+74*u^3 = 74*((u-3)*(u-204)*(u-231)) := by
  have hp : (421 : E) = 0 := CharP.cast_eq_zero E 421
  linear_combination (77*u^2-8512*u+24850)*hp

theorem red_cube {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) :
    ∃ a ∈ ({70,137,214} : Finset K), FRed (cubeScale y) a := by
  have h : Red (solalpha y) 306 := by
    have h := red_solalpha hp
    simpa only [FRed,map_ofNat] using h
  have eq := (scale_properties hy).2.1
  obtain ⟨t,ht⟩ := cubic_red (x:=cubeScale y) (Red.of_nat 0) (Red.of_nat 0) h.neg
    (by simp [eq])
  have he := (ht.pow 3).sub h
  rw [eq,sub_self] at he
  have he' := he.zero_right
  rw [scale_split,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero] at he'
  rcases he' with (rfl|rfl)|rfl
  · exact ⟨70,by decide,by simpa only [FRed,map_ofNat] using ht⟩
  · exact ⟨137,by decide,by simpa only [FRed,map_ofNat] using ht⟩
  exact ⟨214,by decide,by simpa only [FRed,map_ofNat] using ht⟩

theorem red_finite {y x : ℝ} (hp : Phi y = 0) (hx : finiteTest y x = 0) :
    ∃ a ∈ ({3,204,231} : Finset K), FRed x a := by
  have d : Red (pos0 y) 322 := by simpa only [FRed,map_ofNat] using red_pos0 hp
  have c : Red (pos1 y) 194 := by simpa only [FRed,map_ofNat] using red_pos1 hp
  have b : Red (pos2 y) 5 := by simpa only [FRed,map_ofNat] using red_pos2 hp
  have a : Red (pos3 y) 74 := by simpa only [FRed,map_ofNat] using red_pos3 hp
  have ha : (74:E) ≠ 0 := by simpa only [map_ofNat,map_zero] using embed.injective.ne (show (74:K) ≠ 0 by decide)
  have hr : pos3 y ≠ 0 := (red_pos3 hp).nonzero (by decide)
  obtain ⟨t,ht⟩ := cubic_red (x:=x) (b.div a ha) (c.div a ha) (d.div a ha)
    (by unfold finiteTest at hx; field_simp; linear_combination hx)
  have he := ((d.add (c.mul ht)).add (b.mul (ht.pow 2))).add (a.mul (ht.pow 3))
  unfold finiteTest at hx
  rw [hx] at he
  have he' := he.zero_right
  rw [pos_split,mul_eq_zero] at he'
  replace he' := he'.resolve_left ha
  rw [mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero] at he'
  rcases he' with (rfl|rfl)|rfl
  · exact ⟨3,by decide,by simpa only [FRed,map_ofNat] using ht⟩
  · exact ⟨204,by decide,by simpa only [FRed,map_ofNat] using ht⟩
  exact ⟨231,by decide,by simpa only [FRed,map_ofNat] using ht⟩

#print axioms red_cube
#print axioms red_finite
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
