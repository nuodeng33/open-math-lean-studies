module
public import StructureCompetition.Physical45.FiveReductionMatrix
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open RawPolynomial Marks45 Transition45 MvPolynomial Topology Filter
noncomputable section
abbrev Vec := Fin 39 → ℝ

def idx : Input → Fin 39
 | .shared i => ⟨i.val,by omega⟩
 | .left i => ⟨11+i.val,by omega⟩
 | .right i => ⟨24+i.val,by omega⟩
 | .p => 37 | .q => 38 | _ => 0

theorem idx_real {i : Input} (hh : i≠.half) (ht:i≠.target) : colInput (idx i)=i := by
 cases i with
 | shared j | left j | right j => fin_cases j <;> rfl
 | p | q => rfl
 | half | target => contradiction

theorem idx_col (j : Fin 39) : idx (colInput j)=j := by
 unfold colInput;split_ifs <;> apply Fin.ext <;> simp [idx] <;> omega

theorem not_half (j : Fin 39) : colInput j≠.half := by unfold colInput;split_ifs <;> decide +revert
theorem not_target (j : Fin 39) : colInput j≠.target := by unfold colInput;split_ifs <;> decide +revert

theorem read_coord (x : Vec) (T : ℝ) {l : Input} (hh:l≠.half) (ht:l≠.target) :
 values (unpack x) T l=x (idx l) := by cases l <;> first | rfl | contradiction

theorem basis_values (x : Vec) (j : Fin 39) (T t : ℝ) :
 values (unpack (x+t • Pi.single j (1:ℝ))) T =
 Function.update (values (unpack x) T) (colInput j) (values (unpack x) T (colInput j)+t) := by
 funext u
 by_cases he:u=colInput j
 · subst u
   rw [Function.update_self,read_coord _ _ (not_half _) (not_target _),read_coord _ _ (not_half _) (not_target _),idx_col]
   simp
 · rw [Function.update_of_ne he]
   by_cases hh:u=.half
   · subst u;rfl
   by_cases ht:u=.target
   · subst u;rfl
   rw [read_coord _ _ hh ht,read_coord _ _ hh ht]
   have hn : idx u≠j := fun h=>he ((idx_real hh ht).symm.trans (congrArg colInput h))
   simp [Pi.single_eq_of_ne hn]

def jac (w : Cubic) (d : Ordered) (i j : Fin 39) : ℝ :=
 eval₂ (Int.castRingHom ℝ) (values d (nil w i)) (pderiv (colInput j) (rowPoly (address (slot i))))

theorem packed_partial (w : Cubic) (x : Vec) (i j : Fin 39) :
 HasDerivAt (fun t:ℝ=>clearedRows w (unpack (x+t • Pi.single j (1:ℝ))) i)
 (jac w (unpack x) i j) 0 := by
 have fe : (fun t:ℝ=>clearedRows w (unpack (x+t • Pi.single j (1:ℝ))) i)=
   (fun t:ℝ=>eval₂ (Int.castRingHom ℝ) (Function.update (values (unpack x) (nil w i)) (colInput j)
      (values (unpack x) (nil w i) (colInput j)+t)) (rowPoly (address (slot i)))) := by
    funext t;rw [←row_eval,basis_values]
 rw [fe];exact eval_derivative .. 

theorem cleared_differentiable {w : Cubic} {d : Ordered} (ha:ascending d) :
 DifferentiableAt ℝ (clearedRows w) d := by
 have h : DifferentiableAt ℝ (model 0 ∘ Marks45.forget) d :=
   ((fixed_table model model_smooth 0).differentiable (by simp)).differentiableAt.comp d
     ((forget_smooth ha).differentiableAt (by simp))
 have hq : DifferentiableAt ℝ (fun e:Ordered => gapOrd e^2) d := by unfold gapOrd;fun_prop
 exact (hq.smul (h.sub_const (nil w))).congr_of_eventuallyEq
  ((ascending_open.eventually_mem ha).mono (fun e he=>clearedRows_eq w e he))

theorem packed_matrix {w : Cubic} {x : Vec} (ha:ascending (unpack x)) :
 LinearMap.toMatrix' (fderiv ℝ (clearedRows w ∘ unpack) x).toLinearMap = jac w (unpack x) := by
 have hc : DifferentiableAt ℝ (clearedRows w ∘ unpack) x :=
   (cleared_differentiable ha).comp x coordinateEquiv.differentiableAt
 ext i j
 change ((fderiv ℝ (clearedRows w ∘ unpack) x) (Pi.single j 1)) i = _
 have hl := ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single j (1:ℝ))).const_add x
 have hm : HasDerivAt (fun t:ℝ=>x+t • Pi.single j (1:ℝ)) (Pi.single j 1) 0 := by simpa using hl
 have hc0 : HasFDerivAt (clearedRows w ∘ unpack) (fderiv ℝ (clearedRows w ∘ unpack) x) (x+(0:ℝ) • Pi.single j (1:ℝ)) := by simpa using hc.hasFDerivAt
 have hd := hc0.comp_hasDerivAt 0 hm
 have he := ((ContinuousLinearMap.proj (R:=ℝ) i : Active →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd)
 exact he.unique (packed_partial w x i j)
#print axioms packed_matrix
end
end StructureCompetition.Physical45.Radial.FiveReduction
