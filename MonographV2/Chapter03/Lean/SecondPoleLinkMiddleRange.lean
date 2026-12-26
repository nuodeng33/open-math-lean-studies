import SecondPoleLinkBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Chapter 3, second-family intermediate range. The normalized surviving
column is linear, so the parameter in the older quadratic column is zero.
The remaining equations eliminate directly over any characteristic-zero
field, without selecting a real embedding of the residue. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

variable {K : Type} [Field K] [CharZero K]

/-- The polar equations are inconsistent. The arithmetic yields p=145
if f is nonzero, contradicting its quadratic. If f vanishes, the other
direction and its extra column vanish together. -/
theorem middle_polar_impossible (p b f Q η H : K)
    (hb : b = -(3*p+4)/16)
    (he : η+(2*p+20/3)*f+2*b*Q=0)
    (hd : (9*p^2+40)*f+12*b*Q=0)
    (hH : H-(3*p^2+4*p)*f+2*η+6*b*Q+p*Q=0)
    (hm : ¬ (f=0 ∧ Q=0)) (hz : H=0) (hη : η= -6*b*Q) : False := by
  have hbq : 12*b*Q=(6*p+20)*f := by linear_combination 3*(hη-he)
  have h₁ : (3*p^2+2*p+20)*f=0 := by linear_combination (hd-hbq)/3
  have h₂ : p*Q=(5*p-10)*f := by
    linear_combination hH-hz-2*hη+h₁+hbq/2
  have h₃ : 12*Q=(10-69*p)*f := by
    rw [hb] at hbq
    linear_combination -4*hbq-9*h₂
  have h₄ : (p-145)*f=0 := by
    linear_combination (p*h₃-12*h₂-23*h₁)/4
  have hf : f=0 := by
    rcases mul_eq_zero.mp h₄ with h|h
    · rw [sub_eq_zero.mp h] at h₁
      exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
    exact h
  exact hm ⟨hf,by rw [hf] at h₃;linear_combination h₃/12⟩

/-- A zero active column is also impossible on the integral chart. -/
theorem middle_no_column (p f η H X : K) (hf : f ≠ 0)
    (he : η+(2*p+20/3)*f=0)
    (hd : (9*p^2+40)*f=0)
    (hH : H-(3*p^2+4*p)*f+2*η=0)
    (hx : η=X*H) (hr : -H*X^2/6+2*f/3=0) : False := by
  have eq : η^2=4*f*H := by rw [hx];linear_combination -6*H*hr
  have eη : η= -(2*p+20/3)*f := by linear_combination he
  have eH : H=(3*p^2+4*p)*f-2*η := by linear_combination hH
  rw [eH,eη] at eq
  have h : (p-5)*f^2=0 := by
    linear_combination -3*eq/16-f*hd/6
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hf))
  rw [hp] at hd
  exact hf ((mul_eq_zero.mp hd).resolve_left (by norm_num))

/-- The low rows in order 4 through 10, after g=1. A nonzero direction
is retained on the opposite side even when Q vanishes. -/
theorem middle_center (p q a b f s r n η H Q X U : K)
    (hc : q=1 ∨ (q=0 ∧ p=1))
    (hm : ¬ (a=0 ∧ f=0 ∧ s=0 ∧ Q=0))
    (hH : H=120*a*b+n)
    (h4 : -η*q/3-2*p*q*f/3+2*p^2*s*r=0)
    (h5 : -f+2*s=0) (h6 : -1+2*r=0)
    (h7 : η/2-6*(a+b*f)-4*(a*r+b*s)-2*p*(f*r+s)-2*q*f/3+b*Q=0)
    (h8 : -8*a-3*p*s-2*q*f=0)
    (h9 : -8*b-3*p*r-2*q=0)
    (h10 : -8*a*b+n/3-9*p*(a*r+b*s)-4*p^2*s*r+
      q*(2*η/3-6*(a+b*f)+2*b*Q)-4*p*q*(f*r+s)/3+2*p*q*Q*r/3=0)
    (hx : (H=0 ∧ η= -6*b*Q) ∨
      (η=X*H ∧ -H*X^2/6-b*Q*X+2*f/3=0 ∧
        (q=1 → -8*a*X^3+5*f*X^2/3+f*U-Q*X^2/3-X*s=0 ∧
          -8*b*X^3+5*X^2/3+U-X*r=0))) :
    q=1 ∧ p= -4/3 ∧ a=0 ∧ b=0 ∧ f=0 ∧ s=0 ∧ r=1/2 ∧
      η=0 ∧ X=0 ∧ U=0 ∧ Q≠0 ∧ n=4*Q/3 ∧ H=4*Q/3 := by
  have hs : s=f/2 := by linear_combination h5/2
  have hr : r=1/2 := by linear_combination h6/2
  rw [hs] at h8
  rw [hr] at h9
  have ha : a=b*f := by linear_combination (f*h9-h8)/8
  have hb : b= -(3*p+4*q)/16 := by linear_combination -h9/8
  have hnon : ¬ (f=0 ∧ Q=0) := by
    rintro ⟨h,k⟩
    exact hm ⟨by rw [ha,h,mul_zero],h,by rw [hs,h,zero_div],k⟩
  have he : η+(2*p+20*q/3)*f+2*b*Q=0 := by
    rw [hs,hr,ha,hb] at h7
    rw [hb]
    linear_combination 2*h7
  have hD : (9*p^2+40*q^2)*f+12*q*b*Q=0 := by
    rw [hs,hr] at h4
    linear_combination 18*h4+6*q*he
  have hT : H-(3*p^2+4*p*q)*f+2*q*η+6*q*b*Q+p*q*Q=0 := by
    rw [hs,hr,ha,hb] at h10
    have hh := hH
    rw [ha,hb] at hh
    rw [hb]
    linear_combination hh+3*h10
  have hq : q=1 := by
    rcases hc with h|⟨hq,hp⟩
    · exact h
    rw [hq,hp] at hb hD he hT
    have hf : f=0 := by linear_combination hD/9
    have hz : H=0 := by rw [hf] at hT;linear_combination hT
    rw [hf,hb] at he
    apply False.elim
    apply hnon
    refine ⟨hf,?_⟩
    rcases hx with ⟨_,h⟩ | ⟨h,_⟩
    · rw [hb] at h
      linear_combination 4*(he-h)/3
    rw [hz] at h
    linear_combination -8*(he-h)/3
  rw [hq] at he hD hT hb
  have he' : η+(2*p+20/3)*f+2*b*Q=0 := by linear_combination he
  have hd' : (9*p^2+40)*f+12*b*Q=0 := by linear_combination hD
  have hT' : H-(3*p^2+4*p)*f+2*η+6*b*Q+p*Q=0 := by linear_combination hT
  have hb' : b= -(3*p+4)/16 := by linear_combination hb
  rcases hx with ⟨h,h'⟩ | ⟨hη,hX,hc'⟩
  · exact (middle_polar_impossible p b f Q η H hb' he' hd' hT' hnon h h').elim
  have hQ : Q ≠ 0 := by
    intro hz
    have hf : f ≠ 0 := fun h => hnon ⟨h,hz⟩
    rw [hz] at he' hd' hT' hX
    exact middle_no_column p f η H X hf (by linear_combination he') (by linear_combination hd')
      (by linear_combination hT') hη (by linear_combination hX)
  obtain ⟨hu,hv⟩ := hc' hq
  have hX0 : X=0 := by
    have h : Q*X^2=0 := by
      rw [ha,hs] at hu
      rw [hr] at hv
      linear_combination -3*(hu-f*hv)
    exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hQ))
  rw [hX0] at hX hη hv
  have hf : f=0 := by linear_combination 3*hX/2
  have hη0 : η=0 := by linear_combination hη
  have hb0 : b=0 := by
    have h : b*Q=0 := by rw [hf,hη0] at he';linear_combination he'/2
    exact (mul_eq_zero.mp h).resolve_right hQ
  have hp : p= -4/3 := by linear_combination 16*(hb'-hb0)/3
  have ha0 : a=0 := by rw [ha,hf,mul_zero]
  have hh : H=4*Q/3 := by rw [hp,hb0,hf,hη0] at hT';linear_combination hT'
  have hn : n=4*Q/3 := by rw [ha0] at hH;linear_combination hh-hH
  exact ⟨hq,hp,ha0,hb0,hf,by rw [hs,hf,zero_div],hr,hη0,hX0,
    by linear_combination hv,hQ,hn,hh⟩

/-- No choice of unit in the second column is prescribed. The equations
force g to be nonzero, so dividing through by g does not lose a branch. -/
theorem middle_center_raw (p q a b f g s r n η H Q X U : K)
    (hc : q=1 ∨ (q=0 ∧ p=1))
    (hA : ¬ (a=0 ∧ f=0 ∧ s=0 ∧ Q=0))
    (hB : ¬ (b=0 ∧ g=0 ∧ r=0))
    (hH : H=120*a*b+n)
    (h4 : -η*q/3-2*p*q*f*g/3+2*p^2*s*r=0)
    (h5 : -f+2*s=0) (h6 : -g+2*r=0)
    (h7 : η/2-6*(a*g+b*f)-4*(a*r+b*s)-2*p*(f*r+g*s)-2*q*f*g/3+b*Q=0)
    (h8 : -8*a-3*p*s-2*q*f=0)
    (h9 : -8*b-3*p*r-2*q*g=0)
    (h10 : -8*a*b+n/3-9*p*(a*r+b*s)-4*p^2*s*r+
      q*(2*η/3-6*(a*g+b*f)+2*b*Q)-4*p*q*(f*r+g*s)/3+2*p*q*Q*r/3=0)
    (hx : (H=0 ∧ η= -6*b*Q) ∨
      (η=X*H ∧ -H*X^2/6-b*Q*X+2*f*g/3=0 ∧
        (q=1 → -8*a*X^3+5*f*X^2/3+f*U-Q*X^2/3-X*s=0 ∧
          -8*b*X^3+5*g*X^2/3+g*U-X*r=0))) :
    q=1 ∧ p= -4/3 ∧ a=0 ∧ b=0 ∧ f=0 ∧ s=0 ∧ g≠0 ∧ r=g/2 ∧
      η=0 ∧ X=0 ∧ U=0 ∧ Q≠0 ∧ n=4*Q*g/3 ∧ H=4*Q*g/3 := by
  have hg : g≠0 := by
    intro h
    rw [h] at h6 h9
    have hr : r=0 := by linear_combination h6/2
    rw [hr] at h9
    exact hB ⟨by linear_combination -h9/8,h,hr⟩
  have hcenter : q=1 ∧ p= -4/3 ∧ a=0 ∧ b/g=0 ∧ f=0 ∧ s=0 ∧ r/g=1/2 ∧
      η/g=0 ∧ X=0 ∧ U=0 ∧ Q≠0 ∧ n/g=4*Q/3 ∧ H/g=4*Q/3 := by
    refine middle_center p q a (b/g) f s (r/g) (n/g) (η/g) (H/g) Q X U hc hA
      ?_ ?_ h5 ?_ ?_ h8 ?_ ?_ ?_
    · apply mul_left_cancel₀ hg
      field_simp
      linear_combination hH
    · apply mul_left_cancel₀ hg
      linear_combination (norm := (field_simp; ring)) h4
    · rw [←mul_div_assoc]
      have h : 2*r=g := by linear_combination h6
      rw [h,div_self hg];ring
    · apply mul_left_cancel₀ hg
      linear_combination (norm := (field_simp; ring)) h7
    · apply mul_left_cancel₀ hg
      linear_combination (norm := (field_simp; ring)) h9
    · apply mul_left_cancel₀ hg
      linear_combination (norm := (field_simp; ring)) h10
    rcases hx with ⟨h,h'⟩ | ⟨h,h',hh⟩
    · left
      exact ⟨by rw [h,zero_div],by rw [h'];ring⟩
    right
    refine ⟨by rw [h];ring,?_,?_⟩
    · apply mul_left_cancel₀ hg
      linear_combination (norm := (field_simp; ring)) h'
    intro hq
    refine ⟨(hh hq).1,?_⟩
    apply mul_left_cancel₀ hg
    linear_combination (norm := (field_simp; ring)) (hh hq).2
  obtain ⟨hq,hp,ha,hb,hf,hs,hr,he,hx',hu,hQ,hn,hH'⟩ := hcenter
  rw [div_eq_iff hg] at hb hr he hn hH'
  exact ⟨hq,hp,ha,by rw [hb,zero_mul],hf,hs,hg,by rw [hr];ring,by rw [he,zero_mul],
    hx',hu,hQ,by rw [hn];ring,by rw [hH'];ring⟩


section
variable {F R Γ : Type} [Field F] [CommRing R] [IsLocalRing R]
  [CharZero (IsLocalRing.ResidueField R)] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation F Γ) (ι : R →+* F) (hinj : Function.Injective ι)
  (hv : ∀ x, (∃ y, ι y=x) ↔ v x ≤ 1)
local notation "ρ" => IsLocalRing.residue R

include hinj hv in
/-- Choose the two intermediate slopes inside the original valuation ring.
A surviving leading column fixes both orders, with a strict cancellation on
3 t³ + 4 c² in the original field. -/
theorem middle_scales (t c : F) (ht : 1 < v t) (hlo : v t < v c)
    (hhi : v c < (v t)^2) :
    ∃ (μ : F) (P S : R), μ ≠ 0 ∧ v μ < 1 ∧
      ι P = (t/c)/μ ∧ ι S = (c/t^2)/μ ∧
      (ρ S=1 ∨ (ρ S=0 ∧ ρ P=1)) ∧
      (ρ S=1 → μ=c/t^2) ∧
      (ρ S=1 → ρ P= -4/3 →
        (v t)^3 = (v c)^2 ∧ v (3*t^3+4*c^2) < (v c)^2) := by
  have htp := zero_lt_one.trans ht
  have hcp := htp.trans hlo
  have ht0 := (_root_.map_ne_zero v).mp htp.ne'
  have hc0 := (_root_.map_ne_zero v).mp hcp.ne'
  have hp : t/c ≠ 0 := div_ne_zero ht0 hc0
  have hs : c/t^2 ≠ 0 := div_ne_zero hc0 (pow_ne_zero _ ht0)
  have hp' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hp)
  have hs' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hs)
  rcases le_or_gt (v (t/c)) (v (c/t^2)) with h|h
  · have ha : v (c/t^2)<1 := by
      rw [map_div₀,map_pow]
      exact (div_lt_one₀ (pow_pos htp 2)).mpr hhi
    obtain ⟨P,hP⟩ := (hv ((t/c)/(c/t^2))).mpr
      (by rw [map_div₀];exact (div_le_one₀ hs').mpr h)
    refine ⟨c/t^2,P,1,hs,ha,hP,by rw [map_one,div_self hs],Or.inl (map_one ρ),fun _ => rfl,?_⟩
    intro _ hr
    have hP' : ι P=t^3/c^2 := by rw [hP];field_simp
    have hu : v (ι P)=1 := (residue_unit v ι hinj hv P).mp (by rw [hr];norm_num)
    rw [hP',map_div₀,map_pow,map_pow] at hu
    refine ⟨(div_eq_one_iff_eq (pow_pos hcp 2).ne').mp hu,?_⟩
    have hz : ρ (3*P+4)=0 := by rw [map_add,map_mul,map_ofNat,map_ofNat,hr];norm_num
    have ht' : v (ι (3*P+4)) < 1 := lt_of_le_of_ne
      ((hv _).mp ⟨_,rfl⟩) (fun h1 => (residue_unit v ι hinj hv _).mpr h1 hz)
    have he : 3*t^3+4*c^2=ι (3*P+4)*c^2 := by
      rw [map_add,map_mul,map_ofNat,map_ofNat,hP',add_mul,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hc0)]
    rw [he,map_mul,map_pow]
    exact mul_lt_of_lt_one_left (pow_pos hcp 2) ht'
  have ha : v (t/c)<1 := by rw [map_div₀];exact (div_lt_one₀ hcp).mpr hlo
  have hle : v ((c/t^2)/(t/c))<1 := by
    rw [map_div₀]
    exact (div_lt_one₀ hp').mpr h
  obtain ⟨S,hS⟩ := (hv _).mpr hle.le
  have hz : ρ S=0 := by
    by_contra hne
    have he := (residue_unit v ι hinj hv S).mp hne
    rw [hS] at he
    exact hle.ne he
  have he : ρ S≠1 := by rw [hz];exact zero_ne_one
  exact ⟨t/c,1,S,hp,ha,by rw [map_one,div_self hp],hS,Or.inr ⟨hz,map_one ρ⟩,
    fun h => (he h).elim,fun h => (he h).elim⟩

#print axioms middle_scales
end

#print axioms middle_center_raw
#print axioms middle_polar_impossible
#print axioms middle_no_column
#print axioms middle_center
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Both linear label columns, prior to exchanging the two directions.
The second maximum may include the mixed intercept and the mixed top.
Rows seven and ten force the second direction itself to attain the maximum. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {K : Type} [Field K] [CharZero K]

theorem middle_two_columns (p q a b f g s r n η H Q R X U : K)
    (hc : q=1 ∨ (q=0 ∧ p=1))
    (hA : ¬ (a=0 ∧ f=0 ∧ s=0 ∧ Q=0))
    (hB : ¬ (b=0 ∧ g=0 ∧ r=0 ∧ R=0 ∧ n=0 ∧ η=0))
    (hqr : Q*R=0)
    (hH : H=120*a*b+n)
    (h4 : -η*q/3-2*p*q*f*g/3+2*p^2*s*r=0)
    (h5 : -f+2*s=0) (h6 : -g+2*r=0)
    (h7 : η/2-6*(a*g+b*f)-4*(a*r+b*s)-2*p*(f*r+g*s)-2*q*f*g/3+b*Q+a*R=0)
    (h8 : -8*a-3*p*s-2*q*f=0)
    (h9 : -8*b-3*p*r-2*q*g=0)
    (h10 : -8*a*b+n/3-9*p*(a*r+b*s)-4*p^2*s*r+
      q*(2*η/3-6*(a*g+b*f)+2*b*Q+2*a*R)-4*p*q*(f*r+g*s)/3+
      2*p*q*(Q*r+R*s)/3=0)
    (hx : (H=0 ∧ η= -6*(b*Q+a*R)) ∨
      (η=X*H ∧ -H*X^2/6-(b*Q+a*R)*X+2*f*g/3=0 ∧
        (q=1 → -8*a*X^3+5*f*X^2/3+f*U-Q*X^2/3-X*s=0 ∧
          -8*b*X^3+5*g*X^2/3+g*U-R*X^2/3-X*r=0))) :
    q=1 ∧ p= -4/3 ∧ a=0 ∧ b=0 ∧ η=0 ∧ X=0 ∧ U=0 ∧ n=H ∧ n≠0 ∧
      ((R=0 ∧ Q≠0 ∧ f=0 ∧ s=0 ∧ g≠0 ∧ r=g/2 ∧ n=4*Q*g/3) ∨
       (Q=0 ∧ R≠0 ∧ g=0 ∧ r=0 ∧ f≠0 ∧ s=f/2 ∧ n=4*R*f/3)) := by
  have hB' : ¬ (b=0 ∧ g=0 ∧ r=0 ∧ R=0) := by
    rintro ⟨hb,hg,hr,hR⟩
    rw [hb,hg,hr,hR] at h7 h10
    have hη : η=0 := by linear_combination 2*h7
    rw [hη] at h10
    exact hB ⟨hb,hg,hr,hR,by linear_combination 3*h10,hη⟩
  by_cases hR : R=0
  · have hB'' : ¬ (b=0 ∧ g=0 ∧ r=0) :=
      fun h => hB' ⟨h.1,h.2.1,h.2.2,hR⟩
    rw [hR] at h7 h10 hx
    obtain ⟨hq,hp,ha,hb,hf,hs,hg,hr,hη,hX,hU,hQ,hn,hh⟩ :=
      middle_center_raw p q a b f g s r n η H Q X U hc hA hB'' hH h4 h5 h6
        (by linear_combination h7) h8 h9 (by linear_combination h10) (by
          rcases hx with ⟨h,k⟩|⟨h,k,l⟩
          · exact Or.inl ⟨h,by linear_combination k⟩
          right
          refine ⟨h,by linear_combination k,fun ht => ⟨(l ht).1,?_⟩⟩
          linear_combination (l ht).2)
    have hne : n≠0 := by
      rw [hn]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hQ) hg) (by norm_num)
    exact ⟨hq,hp,ha,hb,hη,hX,hU,hn.trans hh.symm,hne,Or.inl ⟨hR,hQ,hf,hs,hg,hr,hn⟩⟩
  have hQ := (mul_eq_zero.mp hqr).resolve_right hR
  have hA' : ¬ (a=0 ∧ f=0 ∧ s=0) :=
    fun h => hA ⟨h.1,h.2.1,h.2.2,hQ⟩
  rw [hQ] at h7 h10 hx
  obtain ⟨hq,hp,hb,ha,hg,hr,hf,hs,hη,hX,hU,hR',hn,hh⟩ :=
    middle_center_raw p q b a g f r s n η H R X U hc hB' hA' (by linear_combination hH)
      (by linear_combination h4) h6 h5 (by linear_combination h7) h9 h8
      (by linear_combination h10) (by
        rcases hx with ⟨h,k⟩|⟨h,k,l⟩
        · exact Or.inl ⟨h,by linear_combination k⟩
        right
        refine ⟨h,by linear_combination k,fun ht => ⟨(l ht).2,?_⟩⟩
        linear_combination (l ht).1)
  have hne : n≠0 := by
    rw [hn]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR') hf) (by norm_num)
  exact ⟨hq,hp,ha,hb,hη,hX,hU,hn.trans hh.symm,hne,Or.inr ⟨hQ,hR',hg,hr,hf,hs,hn⟩⟩

#print axioms middle_two_columns
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Recover the two possible scale tables directly from the three columns
in the original field. An enlarged mixed scale is permitted at the start. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section

variable {F R Γ : Type} [Field F] [CommRing R] [IsLocalRing R]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (i : R →+* F) (hinj : Function.Injective i)
    (hv : ∀ x, (∃ a, i a = x) ↔ v x ≤ 1)
local notation "ρ" => IsLocalRing.residue R

include hinj hv in
theorem middle_table (z μ A B c₀ c₁ c₂ : F)
    (hz : z≠0) (hμ : μ≠0) (hs : v μ<1) (hA : A≠0) (hB : B≠0)
    (h₀ : v c₀=1) (h₁ : v c₁=1) (h₂ : v c₂=1)
    (n Q R' : R) (hn : i n = z*c₀/(A*B))
    (hQ : i Q = μ*z*c₁/A) (hR : i R' = μ*c₂/B) :
    ρ Q * ρ R' = 0 ∧
    (ρ n≠0 →
      (ρ Q≠0 → v A=v μ*v z ∧ v B=(v μ)⁻¹) ∧
      (ρ R'≠0 → v A=v (z/μ) ∧ v B=v μ)) := by
  have hzp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hz)
  have hμ0 := (_root_.map_ne_zero v).mpr hμ
  have hab := (_root_.map_ne_zero v).mpr (mul_ne_zero hA hB)
  have hab' := pos_iff_ne_zero.mpr hab
  have hle := (hv _).mp ⟨n,rfl⟩
  rw [hn,map_div₀,map_mul,h₀,mul_one] at hle
  have hle' := (div_le_one₀ hab').mp hle
  rw [map_mul] at hle'
  have hn' : ρ n ≠ 0 ↔ v z=v A*v B := by
    rw [residue_unit v i hinj hv,hn,map_div₀,map_mul,h₀,mul_one,div_eq_one_iff_eq hab,map_mul]
  have hQ' : ρ Q ≠ 0 ↔ v A=v μ*v z := by
    rw [residue_unit v i hinj hv,hQ,map_div₀,map_mul,map_mul,h₁,mul_one,
      div_eq_one_iff_eq ((_root_.map_ne_zero v).mpr hA),eq_comm]
  have hR' : ρ R' ≠ 0 ↔ v B=v μ := by
    rw [residue_unit v i hinj hv,hR,map_div₀,map_mul,h₂,mul_one,
      div_eq_one_iff_eq ((_root_.map_ne_zero v).mpr hB),eq_comm]
  constructor
  · by_contra h
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h
    rw [hQ'.mp hl,hR'.mp hr,mul_comm (v μ),mul_assoc] at hle'
    have hs' : v μ*v μ < 1 := (mul_le_of_le_one_right zero_le hs.le).trans_lt hs
    exact (mul_lt_of_lt_one_right hzp hs').not_ge hle'
  intro h
  have he := hn'.mp h
  constructor
  · intro ht
    have ha := hQ'.mp ht
    refine ⟨ha,?_⟩
    rw [ha,mul_comm (v μ),mul_assoc] at he
    apply mul_left_cancel₀ hμ0
    rw [mul_inv_cancel₀ hμ0]
    apply mul_left_cancel₀ hzp.ne'
    exact he.symm.trans (mul_one _).symm
  intro ht
  have hb := hR'.mp ht
  rw [hb] at he
  exact ⟨by rw [map_div₀];exact ((div_eq_iff hμ0).mpr he).symm,hb⟩

#print axioms middle_table
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Before taking any initial equations choose a nonzero representative
for each of the two maxima. The second list includes the two possible
mixed enlargements. All quotients stay in the original local ring. -/

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {F R Γ : Type} [Field F] [CommRing R] [IsLocalRing R]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (i : R →+* F) (hinj : Function.Injective i)
    (hv : ∀ x, (∃ a, i a = x) ↔ v x ≤ 1)
local notation "ρ" => IsLocalRing.residue R

include hinj hv in
theorem select_column {n : ℕ} (u : Fin n → F) (hz : ∃ j, u j ≠ 0) :
    ∃ (A : F) (w : Fin n → R), A ≠ 0 ∧
      (∀ j, i (w j)=u j/A) ∧ (∃ j, ρ (w j) ≠ 0) ∧
      (∀ j, v (u j) ≤ v A) ∧ (∃ j, v A = v (u j)) := by
  obtain ⟨j,hj⟩ := hz
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (v ∘ u) ⟨j,Finset.mem_univ _⟩
  have h (m) : v (u m) ≤ v (u k) := hk _ (Finset.mem_univ m)
  have hpos := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hj)).trans_le (h j)
  have hw (m) : ∃ a, i a=u m/u k :=
    (hv _).mpr (by rw [map_div₀];exact (div_le_one₀ hpos).mpr (h m))
  choose w hw using hw
  have hn := (_root_.map_ne_zero v).mp hpos.ne'
  refine ⟨u k,w,hn,hw,⟨k,?_⟩,h,k,rfl⟩
  rw [residue_unit v i hinj hv,hw,div_self hn,map_one]

def firstEntries (z μ σ a f s c₁ : F) : Fin 4 → F :=
  ![a,μ*f,μ*σ*s,μ*z*c₁]

def secondEntries (z μ σ b g r c₀ c₂ η A : F) : Fin 6 → F :=
  ![b,μ*g,μ*σ*r,μ*c₂,z*c₀/A,μ*η/A]

include hinj hv in
theorem middle_choose (z μ σ a b f g s r η c₀ c₁ c₂ : F)
    (hz : z≠0) (hμ : μ≠0) (hs : v μ<1)
    (h₀ : v c₀=1) (h₁ : v c₁=1) (h₂ : v c₂=1) :
    ∃ (A B : F) (w : Fin 4 → R) (y : Fin 6 → R),
      A≠0 ∧ B≠0 ∧
      (∀ j, i (w j)=firstEntries z μ σ a f s c₁ j/A) ∧
      (∀ j, i (y j)=secondEntries z μ σ b g r c₀ c₂ η A j/B) ∧
      v z ≤ v A*v B ∧ v μ*v z ≤ v A ∧ v μ ≤ v B ∧
      (v a < 1 → v f ≤ 1 → v z < 1 → v (σ*s) ≤ 1 → v A < 1) ∧
      ¬ (ρ (w 0)=0 ∧ ρ (w 1)=0 ∧ ρ (w 2)=0 ∧ ρ (w 3)=0) ∧
      ¬ (ρ (y 0)=0 ∧ ρ (y 1)=0 ∧ ρ (y 2)=0 ∧ ρ (y 3)=0 ∧ ρ (y 4)=0 ∧ ρ (y 5)=0) ∧
      ρ (w 3)*ρ (y 3)=0 ∧
      (ρ (y 4)≠0 →
        (ρ (w 3)≠0 → v A=v μ*v z ∧ v B=(v μ)⁻¹) ∧
        (ρ (y 3)≠0 → v A=v (z/μ) ∧ v B=v μ)) := by
  have hc₁ := (_root_.map_ne_zero v).mp (show v c₁≠0 by rw [h₁];exact one_ne_zero)
  have hc₂ := (_root_.map_ne_zero v).mp (show v c₂≠0 by rw [h₂];exact one_ne_zero)
  obtain ⟨A,w,hA,hw,⟨j,hj⟩,hle,⟨l,hl⟩⟩ := select_column v i hinj hv
    (firstEntries z μ σ a f s c₁) ⟨3,mul_ne_zero (mul_ne_zero hμ hz) hc₁⟩
  obtain ⟨B,y,hB,hy,⟨k,hk⟩,hle',_⟩ := select_column v i hinj hv
    (secondEntries z μ σ b g r c₀ c₂ η A) ⟨3,mul_ne_zero hμ hc₂⟩
  have hn : i (y 4) = z*c₀/(A*B) := by
    rw [hy]
    change z*c₀/A/B=z*c₀/(A*B)
    field_simp
  have hcol := middle_table v i hinj hv z μ A B c₀ c₁ c₂ hz hμ hs hA hB h₀ h₁ h₂
    (y 4) (w 3) (y 3) hn (hw 3) (hy 3)
  refine ⟨A,B,w,y,hA,hB,hw,hy,?_,?_,?_,?_,?_,?_,hcol⟩
  · have he : v (z*c₀/A) ≤ v B := hle' 4
    rw [map_div₀,map_mul,h₀,mul_one,div_le_iff₀ (pos_iff_ne_zero.mpr
      ((_root_.map_ne_zero v).mpr hA)),mul_comm] at he
    exact he
  · have he : v (μ*z*c₁) ≤ v A := hle 3
    rwa [map_mul,map_mul,h₁,mul_one] at he
  · have he : v (μ*c₂) ≤ v B := hle' 3
    rwa [map_mul,h₂,mul_one] at he
  · intro ha hf hz' hσ
    rw [hl]
    fin_cases l
    · exact ha
    · change v (μ*f)<1
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hf).trans_lt hs
    · change v (μ*σ*s)<1
      rw [mul_assoc,map_mul]
      exact (mul_le_of_le_one_right zero_le hσ).trans_lt hs
    change v (μ*z*c₁)<1
    rw [map_mul,map_mul,h₁,mul_one]
    exact (mul_le_of_le_one_right zero_le hz'.le).trans_lt hs
  · rintro ⟨ha,hf,he,hq⟩
    apply hj
    fin_cases j <;> assumption
  rintro ⟨hb,hg,he,hq,hn',hη⟩
  apply hk
  fin_cases k <;> assumption

#print axioms select_column
#print axioms firstEntries
#print axioms secondEntries
#print axioms middle_choose
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Pull the true degree-thirteen quadratic into the intermediate chart,
allowing X=μx to have a pole. No division by H, f or g is used. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000

variable {F R Γ : Type} [Field F] [CommRing R] [IsLocalRing R]
    [CharZero (IsLocalRing.ResidueField R)] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (i : R →+* F) (hinj : Function.Injective i)
    (hv : ∀ x, (∃ a, i a = x) ↔ v x ≤ 1)
local notation "ρ" => IsLocalRing.residue R

omit [CharZero (IsLocalRing.ResidueField R)] in
include hinj hv in
theorem strict_zero (a : R) (h : v (i a)<1) : ρ a=0 := by
  by_contra he
  exact h.ne ((residue_unit v i hinj hv a).mp he)

include hinj hv in
theorem scaled_top (x f g H h₀ h₁ A B μ : F)
    (ha : A≠0) (hb : B≠0) (h : H*x^2=6*h₀+6*x*h₁)
    (hmid : v (μ*h₁) ≤ v A*v B) (hsmall : v (μ^2*(3*h₀-2*f*g)) < v A*v B)
    (F₀ G₀ H₀ η : R) (hf : i F₀=μ*f/A) (hg : i G₀=μ*g/B)
    (hH : i H₀=H/(A*B)) (he : i η=μ*x*H/(A*B)) :
    ∃ J : R, i J=μ*h₁/(A*B) ∧
      ((1<v (μ*x) ∧ ρ H₀=0 ∧ ρ η=6*ρ J) ∨
       ∃ X : R, i X=μ*x ∧ ρ η=ρ X*ρ H₀ ∧
         -(ρ H₀)*(ρ X)^2/6+ρ J*ρ X+2*ρ F₀*ρ G₀/3=0) := by
  have hpos := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr (mul_ne_zero ha hb))
  obtain ⟨J,hJ⟩ := (hv (μ*h₁/(A*B))).mpr (by
    rw [map_div₀,div_le_one₀ hpos,map_mul v A B]
    exact hmid)
  have hl : v (μ^2*(3*h₀-2*f*g)/(A*B)) < 1 := by
    rw [map_div₀,div_lt_one₀ hpos,map_mul v A B]
    exact hsmall
  obtain ⟨E,hE⟩ := (hv _).mpr hl.le
  have hr : ρ E=0 := strict_zero v i hinj hv E (by rw [hE];exact hl)
  have hh : i η=μ*x*i H₀ := by rw [he,hH];ring
  have hz : i (η-6*J)*(μ*x)=i (4*F₀*G₀+2*E) := by
    rw [map_sub,map_mul,map_ofNat,map_add,map_mul,map_mul,map_mul,map_ofNat,map_ofNat,
      he,hJ,hE,hf,hg]
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    linear_combination (norm := (field_simp; ring)) μ^2*h
  refine ⟨J,hJ,?_⟩
  rcases le_or_gt (v (μ*x)) 1 with hx|hx
  · obtain ⟨X,hX⟩ := (hv _).mpr hx
    have he' : η=X*H₀ := hinj (by rw [map_mul,hX,hh])
    have hz' : (η-6*J)*X=4*F₀*G₀+2*E := hinj (by rw [map_mul,hX,hz])
    rw [he'] at hz'
    have hu := congrArg ρ hz'
    simp only [map_add,map_sub,map_mul,map_ofNat,hr] at hu
    exact Or.inr ⟨X,hX,by rw [he',map_mul],by linear_combination -hu/6⟩
  have hxi : v ((μ*x)⁻¹) < 1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hx
  have hx0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans hx).ne'
  obtain ⟨Z,hZ⟩ := (hv _).mpr hxi.le
  have hzr : ρ Z=0 := strict_zero v i hinj hv Z (by rw [hZ];exact hxi)
  have he' : H₀=Z*η := hinj (by rw [map_mul,hZ,hh,inv_mul_cancel_left₀ hx0])
  have hz' : η-6*J=(4*F₀*G₀+2*E)*Z := hinj (by
    rw [map_mul,hZ,←hz,mul_inv_cancel_right₀ hx0])
  have hu := congrArg ρ hz'
  rw [map_sub,map_mul,map_ofNat,map_mul,hzr,mul_zero] at hu
  exact Or.inl ⟨hx,by rw [he',map_mul,hzr,zero_mul],sub_eq_zero.mp hu⟩

#print axioms strict_zero
#print axioms scaled_top
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
