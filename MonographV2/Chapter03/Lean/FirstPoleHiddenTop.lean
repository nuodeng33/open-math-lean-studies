import FirstPoleTermPlane
import FirstPoleUnits

/-! The eleventh coefficient of the shifted remainder uses the
same odd form as the original high equation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K]

theorem free_h (z : AffineB.Labels K) (d : K) :
    let Y := AffineB.F z
    let T := sectionT Y (origInput z)
    hOf Y (freeFactor z d) = hOf Y T := by
  intro Y T
  have hv : ∀ i, 0 < i → (vOf Y (freeFactor z d)).coeff i=(vOf Y T).coeff i :=
    (free_upper_entries z d).1
  have hw : wOf Y (freeFactor z d)=wOf Y T := (free_difference z d).2.1
  unfold hOf
  rw [hw,hv 3 (by decide),hv 6 (by decide),hv 5 (by decide)]

theorem free_eleven (z : AffineB.Labels K) (d : K) :
    let w := origInput z
    let T := freeFactor z d
    let Y := AffineB.F z
    (Y%ₘT).coeff 11=((w.c-d)*w.x)*hOf Y T := by
  intro w T Y
  let B := sectionT Y w
  have ht : Centered T 12 := freeFactor_center z d
  have hy : Centered Y 32 := AffineB.F_top z
  have high : (vOf Y T).coeff 11=0 := coeff_eq_zero_above (v_top hy ht).degree.le (by decide)
  have eq : (w.c-d)*cut (vOf Y T) 11 (pOf Y T)=cut (vOf Y T) 11 (Y%ₘT) :=
    cut_constant_equation z d 11 (by decide)
  have e : (pOf Y T).coeff 11=(pOf Y B).coeff 11 := (free_difference z d).2.2.2
  have h : hOf Y T=hOf Y B := free_h z d
  have p : (pOf Y B).coeff 11=w.x*hOf Y B := (sectionT_ok hy w).P11
  rw [cut,cut,high,mul_zero,mul_zero,sub_zero,sub_zero,e,p] at eq
  rw [h,mul_assoc]
  exact eq.symm

variable {A : ValuationSubring K} [CharZero (ResidueField A)] {τ : K}
    {D : IntermediateField ℚ (ResidueField A)}

omit [CharZero K] in
theorem known_tiny {x : K} (h : A.valuation x<1) : known A τ D 0 x := by
  refine ⟨⟨h.le,fun i => False.elim (by omega)⟩,?_⟩
  rw [layer_even _ _ (by decide), (red_vanish h.le).mpr h]
  exact D.zero_mem

theorem actual_octic_track (hn : τ≠0) (hs : A.valuation τ<1)
    (z : AffineB.Labels K) (d : K)
    (hx : known A τ D 0 (origInput z).x) (hb : known A τ D 0 (beta z)) :
    let T := freeFactor z d
    let Y := AffineB.F z
    let V := vOf Y T
    let W := wOf Y T
    tracked A τ D V → tracked A τ D (wbar V W) → tracked A τ D (AffineB.octic z) := by
  intro T Y V W v u
  have h : V-AffineB.octic z=C (origInput z).x*wbar V W+C (beta z) := free_octic z d
  have a := v.sub hn ((hx.C.mul hn hs u).add hn hb.C)
  rwa [←h,sub_sub_cancel] at a

#print axioms free_h
#print axioms free_eleven
#print axioms known_tiny
#print axioms actual_octic_track
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
