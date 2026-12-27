import FirstPeakPoleLayerLabels
import FirstPeakPoleLayerMap
import FirstPeakPoleLayerSymmetric
import FirstPeakPoleLayerProgramRead
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Use a polynomial variable in the odd target slot. The first difference is formed over the integral model, before division by its common third power. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 86000
open FiniteLayer
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

def lift (v : ℕ → A) (i : ℕ) : A[X] :=
  if i=16 then X else C (v i)

def plug (v : ℕ → A) (e : A) (i : ℕ) : A :=
  if i=16 then e else v i

def measure (v : ℕ → A) (i : Fin 16) := frame (NormalB.target (labels v)) (data v) i

def free (v : ℕ → A) (i : Fin 16) : A[X] := measure (lift v) i

theorem data_map (φ : A →ₐ[ℚ] B) (v : ℕ → A) :
    mapInput φ (data v)=data (φ ∘ v) := by
  simp only [data,mapInput,expr_map,map_one,map_zero]

theorem measure_map [Nontrivial A] (φ : A →ₐ[ℚ] B) (v : ℕ → A) (i : Fin 16) :
    φ (measure v i)=measure (φ ∘ v) i := by
  rw [measure,measure,←frame_map φ (NormalB.target_top _),NormalB.target_map,data_map,
    labels_map]
  rfl

theorem specialize [Nontrivial A] (v : ℕ → A) (b : A) (i : Fin 16) :
    (free v i).eval b=measure (plug v b) i := by
  let φ := rat (evalRingHom b)
  have e : φ ∘ lift v=plug v b := by
    funext k
    change (lift v k).eval b=_
    by_cases h : k=16 <;> simp [lift,plug,h]
  change φ (measure (lift v) i)=_
  rw [measure_map,e]

theorem free_map [Nontrivial A] (φ : A →ₐ[ℚ] B) (v : ℕ → A) (i : Fin 16) :
    (free v i).map φ.toRingHom=free (φ ∘ v) i := by
  let f := rat (Polynomial.mapRingHom φ.toRingHom)
  have e : f ∘ lift v=lift (φ ∘ v) := by
    funext k
    change (lift v k).map φ.toRingHom=_
    by_cases h : k=16 <;> simp [lift,h]
  change f (measure (lift v) i)=_
  rw [measure_map,e]
  rfl

def signedValue (v : ℕ → A) (i : Fin 16) :=
  if i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7 then (free v i).eval (v 16)
    else symmSlope (v 16) (free v i)

theorem signed_map [Nontrivial A] (φ : A →ₐ[ℚ] B) (v : ℕ → A) (i : Fin 16) :
    φ (signedValue v i)=signedValue (φ ∘ v) i := by
  rw [signedValue,signedValue]
  split
  · have q : φ ((free v i).eval (v 16))=((free v i).map φ.toRingHom).eval (φ (v 16)) :=
      (eval_map_apply (p:=free v i) φ.toRingHom _).symm
    rw [q,free_map]
    rfl
  rw [PolarLayer.slope_map,free_map]
  rfl

#print axioms measure_map
#print axioms specialize
#print axioms free_map
#print axioms signed_map
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc

/-! Strip the formal odd symbol only after the exact quotient checks. The remaining sparse polynomials are even in that symbol. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 86000
open MultiplicationBudget.BReflection.TransferBase64
def good : RP → Bool
  | [] => true
  | (m,_)::p => decide ((m/64^16%64)%2=0) && good p

theorem good_windows (i : Fin 16) : good (windows i)=true := by
  fin_cases i <;> decide +kernel

variable {A : Type} [CommRing A] (v : ℕ → A)
theorem flipped : ∀ n j m : ℕ, (j≤16 → (m/64^(16-j)%64)%2=0) →
    evalMKey (plug v (-v 16)) n j m=evalMKey v n j m
  | 0,_,_,_ => rfl
  | n+1,j,m,h => by
    have e : (plug v (-v 16) j)^(m%64)=v j^(m%64) := by
      by_cases l : j=16
      · subst j
        have q := h le_rfl
        rw [Nat.sub_self,pow_zero,Nat.div_one] at q
        rw [plug,ite_eq_left rfl,show m%64=2*(m%64/2) by omega,pow_mul,pow_mul,neg_sq]
      rw [plug,ite_eq_right l]
    have k (u : j+1≤16) : (m/64/64^(16-(j+1))%64)%2=0 := by
      rw [Nat.div_div_eq_div_mul,←pow_succ',show 16-(j+1)+1=16-j by omega]
      exact h (by omega)
    rw [evalMKey,evalMKey,e,flipped v n _ _ k]

variable [Algebra ℚ A]
theorem flip_value : ∀ p : RP, good p=true →
    value (plug v (-v 16)) p=value v p
  | [],_ => rfl
  | (m,c)::p,h => by
    rw [good,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := flip_value p h.2
    unfold value at e ⊢
    rw [evalR,evalR,e,flipped v 43 0 _ (fun _ => h.1)]

theorem eval_lift (a : A) (p : RP) :
    (value (lift v) p).eval a=value (plug v a) p := by
  let f := rat (evalRingHom a)
  have q : f ∘ lift v=plug v a := by
    funext i
    change (lift v i).eval a=_
    by_cases h : i=16 <;> simp [lift,plug,h]
  change f (evalR 43 (lift v) p)=_
  rw [evalR_naturality,q]
  rfl

theorem at_self (p : RP) : (value (lift v) p).eval (v 16)=value v p := by
  have h : plug v (v 16)=v := by funext j;by_cases e : j=16 <;> simp [plug,e]
  rw [eval_lift,h]

def oddOffset (i : Fin 16) : ℕ := if i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7 then 0 else 3

theorem actual [Nontrivial A] (hv : v 0^(11+1)=0) (i : Fin 16) :
    signedValue v i=v 0^oddOffset i*value v (windows i) := by
  have z : lift v 0=C (v 0) := rfl
  have t : lift v 16=X := rfl
  have nil : lift v 0^(11+1)=0 := by rw [z,←map_pow,hv,map_zero]
  have q := proper (lift v) nil i
  rw [projected_target _ nil,z,t] at q
  change free v i=_ at q
  rw [signedValue,q,oddOffset]
  split
  · rw [pow_zero,one_mul,at_self]
  have e : (value (lift v) (windows i)).eval (-v 16)=(value (lift v) (windows i)).eval (v 16) := by
    rw [at_self,eval_lift,flip_value v _ (good_windows i)]
  rw [←map_pow,slope_line _ _ _ e,at_self]

#print axioms good_windows
#print axioms flip_value
#print axioms eval_lift
#print axioms actual
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc

/-! Each corrected coordinate has a ninth-order error in the original valuation ring after removing the third-power odd scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 86000
variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] (v : ℕ → A)

theorem approximate (hn : ¬IsUnit (v 0)) (i : Fin 16) :
    ∃ e : A, signedValue v i=v 0^oddOffset i*(value v (windows i)+v 0^9*e) := by
  let I : Ideal A := Ideal.span {v 0^12}
  let φ : A →ₐ[ℚ] A ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have iff0 (a : A) : φ a=0 ↔ v 0^12 ∣ a := Ideal.Quotient.eq_zero_iff_dvd _ _
  have nil : φ (v 0)^(11+1)=0 := by rw [←map_pow];exact (iff0 _).mpr dvd_rfl
  have nz : φ 1≠0 := by
    intro z
    have h : v 0 ∣ 1 := dvd_trans (dvd_pow_self _ (by decide : (12:ℕ)≠0)) ((iff0 1).mp z)
    exact hn (isUnit_iff_dvd_one.mpr h)
  let _ : Nontrivial (A ⧸ I) := ⟨⟨φ 1,0,nz⟩⟩
  have h : φ (signedValue v i-v 0^oddOffset i*value v (windows i))=0 := by
    rw [map_sub,signed_map,actual _ nil,map_mul,map_pow]
    have a : φ (value v (windows i))=value (φ ∘ v) (windows i) :=
      evalR_naturality 43 φ _ _
    rw [a]
    exact sub_self _
  obtain ⟨e,he⟩ := (iff0 _).mp h
  have s : oddOffset i=0 ∨ oddOffset i=3 := by unfold oddOffset;split <;> simp
  rcases s with j|j
  · refine ⟨v 0^3*e,?_⟩
    rw [j] at he ⊢
    linear_combination he
  refine ⟨e,?_⟩
  rw [j] at he ⊢
  linear_combination he

#print axioms approximate
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc

/-! The normalized odd equations are forced by the two signed actual solutions. The factor removed here may have any nonzero value. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 86000
variable {K : Type} [Field K] [CharZero K]

def regularInput (v : ℕ → K) (c : K) :=
  Constraints (measure v) c (c*(v 0*v 6)) (v 0*v 4) (v 0^3*v 16*(v 0^2*v 10))

theorem scaled (v : ℕ → K) (c : K) (z : Fin 16 → K)
    (nv : v 0≠0) (no : v 16≠0)
    (hz : ∀ i, signedValue v i=v 0^oddOffset i*z i)
    (p : regularInput v c) (n : regularInput (plug v (-v 16)) c) :
    Constraints z c (c*(v 0*v 6)) (v 0*v 4) (v 0^2*v 10) := by
  let u := plug v (-v 16)
  let b := c*(v 0*v 6)
  let a := 2*v 16*v 0^3
  have ap : a≠0 := mul_ne_zero (mul_ne_zero (by norm_num) no) (pow_ne_zero _ nv)
  have m : plug v (v 16)=v := by funext j;by_cases e : j=16 <;> simp [plug,e]
  have even (i : Fin 16) (hi : i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7) : z i=measure v i := by
    have e := hz i
    rw [signedValue,ite_eq_left hi,oddOffset,ite_eq_left hi,pow_zero,one_mul,specialize,m] at e
    exact e.symm
  have odd (i : Fin 16) (hi : ¬(i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7)) :
      a*z i=measure v i-measure u i := by
    have e := hz i
    rw [signedValue,ite_eq_right hi,oddOffset,ite_eq_right hi] at e
    have q := slope_value (v 16) (free v i)
    rw [e,specialize,specialize,m] at q
    exact (mul_assoc _ _ _).trans q
  have neg : Constraints (measure u) c b (v 0*v 4) (v 0^3*(-v 16)*(v 0^2*v 10)) := n
  have pos : Constraints (measure v) c b (v 0*v 4) (v 0^3*v 16*(v 0^2*v 10)) := p
  have lifted (i j : Fin 16) (hi : ¬(i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7))
      (hj : ¬(j.val=1 ∨ j.val=4 ∨ j.val=6 ∨ j.val=7))
      (l : measure v i+b*measure v j=0) (r : measure u i+b*measure u j=0) :
      z i+b*z j=0 := by
    apply mul_left_cancel₀ ap
    rw [mul_add,mul_left_comm a b,odd i hi,odd j hj,mul_zero]
    linear_combination l-r
  constructor
  · apply mul_left_cancel₀ ap
    rw [odd 0 (by decide),pos.row0,neg.row0,sub_zero,mul_zero]
  · rw [even 1 (by decide),pos.row1]
  · apply mul_left_cancel₀ ap
    rw [odd 2 (by decide),pos.row2,neg.row2,sub_zero,mul_zero]
  · apply mul_left_cancel₀ ap
    rw [odd 3 (by decide),pos.row3,neg.row3,sub_zero,mul_zero]
  · rw [even 4 (by decide),pos.ten]
  · apply mul_left_cancel₀ ap
    rw [mul_add,odd 5 (by decide),mul_zero]
    unfold a
    linear_combination pos.nine-neg.nine
  · rw [even 7 (by decide),even 6 (by decide),pos.six]
  · exact lifted 8 12 (by decide) (by decide) pos.p11 neg.p11
  · exact lifted 9 13 (by decide) (by decide) pos.p7 neg.p7
  · exact lifted 10 14 (by decide) (by decide) pos.p5 neg.p5
  exact lifted 11 15 (by decide) (by decide) pos.p3 neg.p3

#print axioms scaled
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
