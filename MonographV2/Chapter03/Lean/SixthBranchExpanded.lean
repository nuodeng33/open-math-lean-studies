import SixthBranchCoreScale
import SixthBranchHull

/-! Derive both side identities from ordinary support bounds. The wide
chart uses t and Z/t. The intermediate chart uses Z, s and Z³/s.
Every exponent is nonnegative before specializing to the valuation ring. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000
variable {K E : Type} [Field K] [Field E]

def headIndex (i : Fin 11) := i.castSucc.castSucc.castSucc
def hull (p : Block K) (A B D : Fin 11 → Index → ℕ) : Hull K := fun i =>
  ∑ d ∈ (p i).support, C ((p i).coeff d)*part d (X ∘ headIndex)*
    X 11^(A i d)*X 12^(B i d)*X 13^(D i d)

theorem hull_value (p : Block K) (A B D : Fin 11 → Index → ℕ) (γ : K →+* E)
    (x : Column E) (a b c : E) (i : Fin 11) :
    Hull.value (hull p A B D) γ x a b c i =
      ∑ d ∈ (p i).support, γ ((p i).coeff d)*part d x*a^(A i d)*b^(B i d)*c^(D i d) := by
  unfold Hull.value hull
  rw [map_sum]
  have h : (eval₂Hom γ (Hull.joint x a b c)) ∘ (X ∘ headIndex)=x := by
    funext j
    simp only [Function.comp_apply,eval₂Hom_X',Hull.joint,headIndex,fill,Fin.lastCases_castSucc]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [map_mul,map_pow,part_map,h,eval₂Hom_C,eval₂Hom_X']
  rfl

def far (p : Block K) (w k : Column ℕ) :=
  hull p (fun i d => total w d-k i) (fun _ d => d 11) (fun _ _ => 0)

theorem far_scaled {p : Block K} {w k : Column ℕ} (bound : lower p w k)
    (γ : K →+* E) (x : Column E) (t c : E) (i : Fin 11) :
    t^k i*Hull.value (far p w k) γ x t c 0 i=atPoint p γ (raised w t x) (t*c) i := by
  unfold far atPoint
  rw [hull_value,Finset.mul_sum,evaluate]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [part_raised,mul_pow,pow_zero,mul_one]
  have e := bound i d hd
  calc
    _ = γ ((p i).coeff d)*part d x*t^(k i+(total w d-k i))*c^d 11 := by rw [pow_add];ring
    _ = _ := by rw [Nat.add_sub_of_le e,total,pow_add];ring

theorem far_identity {p : Block K} {w k : Column ℕ} (bound : lower p w k)
    (γ : K →+* E) (x : Column E) (t c : E) (ht : t≠0) (hc : c≠0) (i : Fin 11) :
    Hull.value (far p w k) γ x t c 0 i=
      c^k i*atPoint (transform p w k) γ (fun j => x j/c^w j) (t*c) i := by
  apply mul_left_cancel₀ (pow_ne_zero (k i) ht)
  have e : raised w (t*c) (fun j => x j/c^w j)=raised w t x := by
    funext j
    change (t*c)^w j*(x j/c^w j)=t^w j*x j
    rw [mul_pow]
    field_simp
  rw [far_scaled bound,←mul_assoc,←mul_pow,←decompose bound,e]

def deficit (a g : Column ℕ) (i : Fin 11) (d : Index) := g i-level a d

def seam (p : Block K) (w k a g : Column ℕ) :=
  hull p (fun i d => total w d-k i-3*deficit a g i d)
    (fun i d => level a d-g i) (deficit a g)

theorem balance {u k a g : ℕ} (l : k≤u) (r : k+3*g≤u+3*a)
    (Z t : E) (ht : t≠0) :
    Z^k*t^g*(Z^(u-k-3*(g-a))*t^(a-g)*(Z^3/t)^(g-a))=Z^u*t^a := by
  rw [div_pow,div_eq_mul_inv,←pow_mul]
  calc
    _ = Z^(k+(u-k-3*(g-a))+3*(g-a))*t^(g+(a-g))*(t^(g-a))⁻¹ := by
      simp only [pow_add]
      ring
    _ = _ := by
      rw [show k+(u-k-3*(g-a))+3*(g-a)=u by omega,
        show g+(a-g)=a+(g-a) by omega,pow_add,←mul_assoc,mul_assoc _ (t^(g-a)),
        mul_inv_cancel₀ (pow_ne_zero _ ht),mul_one]

def shiftedWeight (w a : Column ℕ) : Column ℕ := fun i => w i+3*a i

theorem shifted_total (w a : Column ℕ) (d : Index) :
    total (shiftedWeight w a) d=total w d+3*level a d := by
  simp only [total,level,shiftedWeight,add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  omega

theorem seam_scaled {p : Block K} {w k a g : Column ℕ} (l : lower p w k)
    (r : lower p (shiftedWeight w a) (shiftedWeight k g))
    (γ : K →+* E) (x : Column E) (Z t : E) (ht : t≠0) (i : Fin 11) :
    Z^k i*t^g i*Hull.value (seam p w k a g) γ x Z t (Z^3/t) i =
      atPoint p γ (raised w Z (raised a t x)) Z i := by
  unfold seam atPoint
  rw [hull_value,Finset.mul_sum,evaluate_raised]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [part_raised]
  have b := r i d hd
  rw [shifted_total] at b
  have z := balance (a:=level a d) (g:=g i) (l i d hd) b Z t ht
  unfold deficit
  calc
    _ = γ ((p i).coeff d)*part d x*(Z^k i*t^g i*
          (Z^(total w d-k i-3*(g i-level a d))*t^(level a d-g i)*(Z^3/t)^(g i-level a d))) := by ring
    _ = _ := by rw [z];ring

def extra : Column ℕ := ![1,1,0,0,0,1,1,1,0,0,2]

theorem shift_motion (x : Column E) (y Z t : E) :
    raised firstWeight Z (motion y t x)=
      shift (3*y/8) (y/16) (raised firstWeight Z (raised extra t x)) Z := by
  funext i
  fin_cases i <;> simp [shift,raised,extra,firstWeight,motion] <;> ring

theorem middle_identity {p : Block K} (y : K) (l : lower p firstWeight order)
    (a : lower (translated p (3*y/8) (y/16)) firstWeight order)
    (b : lower (translated p (3*y/8) (y/16))
      (shiftedWeight firstWeight extra) (shiftedWeight order Boundary.gain))
    (γ : K →+* E) (x : Column E) (Z t : E) (hZ : Z≠0) (ht : t≠0) (i : Fin 11) :
    t^Boundary.gain i*Hull.value
      (seam (translated p (3*y/8) (y/16)) firstWeight order extra Boundary.gain) γ x Z t (Z^3/t) i=
      atPoint (transform p firstWeight order) γ (motion (γ y) t x) Z i := by
  apply mul_left_cancel₀ (pow_ne_zero (order i) hZ)
  rw [←mul_assoc,seam_scaled a b γ x Z t ht i,translated_value,←decompose l,shift_motion]
  simp [map_ofNat]

#print axioms far_identity
#print axioms balance
#print axioms seam_scaled
#print axioms middle_identity
end
end MF25.ReflectionSixthPacket.Lift.Poly.Weighted
