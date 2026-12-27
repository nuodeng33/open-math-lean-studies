import SixthBranchJet
import SixthBranchExpanded

/-! The extra faces can also be checked at the level of the two small
jet computations. At infinity the last scalar is set to zero. On the
common face take the part of the deep initial form with the specified
additional weight. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 29000
variable {K : Type} [Field K]

theorem hull_origin (p : Block K) (A B D : Fin 11 → Index → ℕ) (i : Fin 11) :
    Hull.atOrigin (hull p A B D) i=∑ d ∈ (p i).support, C ((p i).coeff d)*part d X*
      0^(A i d)*0^(B i d)*0^(D i d) := by
  unfold Hull.atOrigin Hull.value hull
  rw [map_sum]
  have h : (eval₂Hom C (Hull.joint (X : Column (Plane K)) 0 0 0)) ∘ (X ∘ headIndex)=X := by
    funext j
    simp only [Function.comp_apply,eval₂Hom_X',Hull.joint,headIndex,fill,Fin.lastCases_castSucc]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [map_mul,map_pow,part_map,h,eval₂Hom_C,eval₂Hom_X']
  rfl

theorem infinity_jet {p : Block K} {w k : Column ℕ} (l : lower p w k) (i : Fin 11) :
    Hull.atOrigin (far p w k) i=(jet (p i) w 0).coeff (k i) := by
  rw [far,hull_origin,jet_coeff]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [pow_zero,mul_one,map_zero]
  by_cases h : total w d=k i
  · rw [ite_eq_left h,h,Nat.sub_self,pow_zero,mul_one]
  · rw [ite_eq_right h,zero_pow (by have := l i d hd;omega),mul_zero,zero_mul]

def homPart (a : Column ℕ) (n : ℕ) (p : Plane K) : Plane K :=
  (eval₂Hom (Polynomial.C.comp (C : K →+* Plane K))
    (raised a (Polynomial.X : Polynomial (Plane K)) (Polynomial.C ∘ (X : Column (Plane K)))) p).coeff n

theorem filter_jet (p : Row K) (w a : Column ℕ) (k g : ℕ) :
    homPart a g ((jet p w 1).coeff k)=∑ d ∈ p.support,
      if total w d=k ∧ level a d=g then C (p.coeff d)*part d X else 0 := by
  rw [homPart,jet_coeff,map_sum,Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases h : total w d=k
  · rw [ite_eq_left h,map_one,one_pow,mul_one,map_mul,eval₂Hom_C,part_map]
    have e : (eval₂Hom (Polynomial.C.comp (C : K →+* Plane K))
        (raised a (Polynomial.X : Polynomial (Plane K)) (Polynomial.C ∘ (X : Column (Plane K))))) ∘ X =
          raised a (Polynomial.X : Polynomial (Plane K)) (Polynomial.C ∘ (X : Column (Plane K))) := funext fun _ => eval₂Hom_X' _ _ _
    rw [e,part_raised,←part_map Polynomial.C,RingHom.comp_apply,mul_comm (Polynomial.X^_),
      ←mul_assoc,←map_mul,Polynomial.coeff_C_mul_X_pow]
    simp only [h,true_and,eq_comm]
  · simp [h]

theorem active_iff {u k j g : ℕ} (l : k≤u) :
    u-k-3*(g-j)=0 ∧ j-g=0 ∧ g-j=0 ↔ u+3*j=k+3*g ∧ j=g := by omega

theorem select (x : Plane K) (a b c : ℕ) :
    x*0^a*0^b*0^c=if a=0 ∧ b=0 ∧ c=0 then x else 0 := by
  by_cases h : a=0
  · by_cases z : b=0
    · by_cases t : c=0
      · simp [h,z,t]
      · simp [h,z,t,zero_pow t]
    · simp [z,zero_pow z]
  · simp [h,zero_pow h]

theorem common_jet {p : Block K} {w k : Column ℕ} (l : lower p w k)
    (a g : Column ℕ) (i : Fin 11) :
    Hull.atOrigin (seam p w k a g) i=
      homPart a (g i) ((jet (p i) (shiftedWeight w a) 1).coeff (shiftedWeight k g i)) := by
  rw [seam,hull_origin,filter_jet]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [select,deficit,shifted_total]
  exact if_congr (active_iff (g:=g i) (j:=level a d) (l i d hd)) rfl rfl

#print axioms infinity_jet
#print axioms filter_jet
#print axioms common_jet
end
end MF25.ReflectionSixthPacket.Lift.Poly.Weighted
