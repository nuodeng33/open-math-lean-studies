module
public import StructureCompetition.Physical45.FiveRawPolynomial
@[expose] public section
namespace StructureCompetition.Physical45.Radial.RawPolynomial
open Marks45 Transition45 MvPolynomial Filter Topology
noncomputable section

theorem eval_derivative {σ : Type*} [DecidableEq σ] (x : σ → ℝ) (j : σ) (f : MvPolynomial σ ℤ) :
 HasDerivAt (fun t : ℝ => eval₂ (Int.castRingHom ℝ) (Function.update x j (x j+t)) f)
 (eval₂ (Int.castRingHom ℝ) x (pderiv j f)) 0 := by
 classical
 have h0 : Function.update x j (x j+(0:ℝ)) = x := by simp
 induction f using MvPolynomial.induction_on with
 | C a => simpa only [eval₂_C,pderiv_C,eval₂_zero,Int.coe_castRingHom] using (hasDerivAt_const (0:ℝ) ((a:ℤ):ℝ))
 | add p q hp hq =>
   simpa only [eval₂_add,map_add,Pi.add_def] using hp.add hq
 | mul_X p i hp =>
   have dv : HasDerivAt (fun t : ℝ => Function.update x j (x j+t) i) (if i=j then 1 else 0) 0 := by
     by_cases h : i=j
     · subst i;simpa using ((hasDerivAt_id' (0:ℝ)).const_add (x j))
     · simpa [Function.update_of_ne h,h] using (hasDerivAt_const (0:ℝ) (x i))
   have d := hp.mul dv
   by_cases hi : i=j
   · subst i;simpa [pderiv_mul,eval₂_mul,eval₂_add,h0,Pi.mul_def,mul_comm,add_comm] using d
   · simpa [pderiv_mul,pderiv_X_of_ne hi,eval₂_mul,eval₂_add,hi,h0,Pi.mul_def,mul_comm,add_comm] using d

def changeChart (d : Ordered) (j : Input) (t : ℝ) : Ordered :=
 match j with
 | .shared i => (Function.update d.1 i (d.1 i+t),d.2)
 | .left i => (d.1,Function.update d.2.1 i (d.2.1 i+t),d.2.2)
 | .right i => (d.1,d.2.1,Function.update d.2.2.1 i (d.2.2.1 i+t),d.2.2.2)
 | .p => (d.1,d.2.1,d.2.2.1,d.2.2.2.1+t,d.2.2.2.2)
 | .q => (d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2+t)
 | _ => d

theorem change_values {d : Ordered} {j : Input} {T t : ℝ}
 (hh : j ≠ .half) (hw : j ≠ .target) :
 values (changeChart d j t) T=Function.update (values d T) j (values d T j+t) := by
 funext k
 cases j <;> cases k <;> simp_all [changeChart,values,Function.update,eq_comm]

/-- Every entry is the genuine derivative along its physical coordinate, of
the published model with no substitution on the other 38 coordinates. -/
theorem physical_coordinate_derivative (w : Cubic) (d : Ordered) (a : Fin 39) (j : Input)
 (hh : j ≠ .half) (hw : j ≠ .target) :
 HasDerivAt (fun t : ℝ => clearedRows w (changeChart d j t) a)
 (eval₂ (Int.castRingHom ℝ) (values d (nil w a)) (pderiv j (rowPoly (address (slot a))))) 0 := by
 have he : (fun t : ℝ => clearedRows w (changeChart d j t) a) =
    (fun t : ℝ => eval₂ (Int.castRingHom ℝ) (Function.update (values d (nil w a)) j (values d (nil w a) j+t))
      (rowPoly (address (slot a)))) := by
   funext t;rw [←row_eval,change_values hh hw]
 rw [he]
 exact eval_derivative _ _ _
#print axioms physical_coordinate_derivative
end
end StructureCompetition.Physical45.Radial.RawPolynomial
