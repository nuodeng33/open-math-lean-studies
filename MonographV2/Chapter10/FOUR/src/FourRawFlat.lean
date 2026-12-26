import FourRawIndex
open Set SignBudget.Pencil MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 2000000
abbrev Flat := {x : Fin 46 → ℝ // x 0 ≠ 0}
abbrev NZ := {x : ℝ // x≠0}
abbrev FlatRows := NZ × (Fin 20→ℝ) × LowerRows

def freeFlatHomeo : FreeSource 4 ≃ₜ Flat where
  toFun x := ⟨fun i => x.val (slotEquiv i),by change x.val (slotEquiv 0)≠0; rw [slotEquiv_zero]; exact x.property⟩
  invFun x := ⟨fun i => x.val (slotEquiv.symm i),by change x.val (slotEquiv.symm (freeReadoutIndex 4))≠0; rw [←slotEquiv_zero,Equiv.symm_apply_apply]; exact x.property⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv x := by apply Subtype.ext; funext i; simp
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_pi fun i => (continuous_apply _).comp continuous_subtypeVal
  continuous_invFun := by apply Continuous.subtype_mk; exact continuous_pi fun i => (continuous_apply _).comp continuous_subtypeVal

def flatForward (x : Flat) : FlatRows :=
  let f := x.val
  (⟨f 0,x.property⟩,
   (fun i => f ⟨26+i.val,by omega⟩),
   ![f 1,f 2,f 3,f 4,f 5,f 6],
   ![f 7,f 8,f 9], ![f 10,f 11,f 12],
   ![f 13,f 14,f 15,f 16], ![f 17,f 18,f 19,f 20],
   f 21/f 0, ![f 22/f 0,f 23/f 0,f 24/f 0,f 25/f 0])

def flatBackward (x : FlatRows) : Flat :=
  let l := x.1.val
  let p := x.2.1
  let r := x.2.2
  let a := r.1
  let b := r.2.1
  let c := r.2.2.1
  let d := r.2.2.2.1
  let e := r.2.2.2.2.1
  let h := r.2.2.2.2.2.1
  let P := r.2.2.2.2.2.2
  ⟨![l,a 0,a 1,a 2,a 3,a 4,a 5,b 0,b 1,b 2,c 0,c 1,c 2,d 0,d 1,d 2,d 3,
    e 0,e 1,e 2,e 3,l*h,l*P 0,l*P 1,l*P 2,l*P 3,
    p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7,p 8,p 9,p 10,p 11,p 12,p 13,p 14,p 15,p 16,p 17,p 18,p 19],
    x.1.property⟩

theorem flatLeft (x : Flat) : flatBackward (flatForward x)=x := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [flatBackward,flatForward] <;> field_simp [x.property]

theorem flatRight (x : FlatRows) : flatForward (flatBackward x)=x := by
  rcases x with ⟨l,p,a,b,c,d,e,h,P⟩
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  simp [flatForward,flatBackward,l.property]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem flatForward_cont : Continuous flatForward := by
  have hf (i : Fin 46) : Continuous fun x : Flat => x.val i := (continuous_apply i).comp continuous_subtypeVal
  have hdiv (i : Fin 46) : Continuous fun x : Flat => x.val i / x.val 0 :=
    (hf i).div (hf 0) (fun x => x.property)
  have hl : Continuous fun x : Flat => (⟨x.val 0,x.property⟩ : NZ) := (hf 0).subtype_mk _
  have hpad : Continuous fun x : Flat => (fun i : Fin 20 => x.val ⟨26+i.val,by omega⟩) :=
    continuous_pi fun i => hf _
  unfold flatForward
  apply hl.prodMk
  apply hpad.prodMk
  repeat' apply Continuous.prodMk
  all_goals first | exact hdiv _ | (apply continuous_pi; intro i; fin_cases i <;> simp <;> first | exact hf _ | exact hdiv _)

theorem flatBackward_cont : Continuous flatBackward := by
  unfold flatBackward
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

def flatRowsHomeo : Flat ≃ₜ FlatRows where
  toFun := flatForward
  invFun := flatBackward
  left_inv := flatLeft
  right_inv := flatRight
  continuous_toFun := flatForward_cont
  continuous_invFun := flatBackward_cont

#print axioms freeFlatHomeo
#print axioms flatRowsHomeo
end
end MF01.FourBoundary
