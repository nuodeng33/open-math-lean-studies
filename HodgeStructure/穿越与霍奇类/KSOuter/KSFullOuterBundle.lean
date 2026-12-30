import KSFullOuterPeriodic

namespace KSOuter.Atlas
open KSSeed Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]

abbrev Column (I : Type*) := Bits I → ℂ
abbrev Op (I : Type*) [Fintype I] [DecidableEq I] := Column I →L[ℂ] Column I

def operator (T : Tensor I) : Op I := T.mulVecLin.toContinuousLinearMap
theorem eval (T : Tensor I) (x : Column I) : operator T x = T *ᵥ x := rfl

theorem multiply (T U : Tensor I) : operator (T*U) = (operator T).comp (operator U) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,eval,eval,eval,Matrix.mulVec_mulVec]

theorem analyticBlock (L : LatticeMap) (b : Bool) (a : Period) (i j : Fin 2) :
    ContDiff ℂ ω (fun x => block L b a x i j) := by
  have p (r s : Fin 2) : ContDiff ℂ ω (fun x => L.twist a x r s) := by
    have k := contDiff_pi.mp ((L.twistAnalytic a).clm_apply (contDiff_const (c:=Pi.single s (1:ℂ)))) r
    simpa only [opEval,Matrix.mulVec_single_one,Matrix.col_apply] using k
  cases b
  · exact p _ _
  fin_cases i <;> fin_cases j <;> simp [block,dress,dualMatrix]
  · exact p _ _
  · exact (p _ _).neg
  · exact (p _ _).neg
  exact p _ _

theorem analyticFactor (u : Slot B) (a : Lattice B) (i j : Fin 2) :
    ContDiff ℂ ω (fun x => u.transport a x i j) :=
  (analyticBlock u.seed u.dual (u.row a) i j).comp (u.form.contDiff.add contDiff_const)

omit [DecidableEq I] in
theorem analyticProduct (F : I → Slot B) (a : Lattice B) (i j : Bits I) :
    ContDiff ℂ ω (fun x => transition F a x i j) := by
  simp only [transition,tensor,Matrix.of_apply]
  exact contDiff_prod fun k _ => analyticFactor (F k) a _ _

structure Multiplier (B : Type*) [Fintype B] where
  value : Lattice B → Ambient B → ℂ
  nonzero : ∀ a z, value a z ≠ 0
  zero : ∀ z, value 0 z = 1
  product : ∀ a b z, value (a+b) z = value a (z+embed b)*value b z
  entire : ∀ a, ContDiff ℂ ω (value a)

def trivial : Multiplier B where
  value _ _ := 1
  nonzero _ _ := one_ne_zero
  zero _ := rfl
  product _ _ _ := (one_mul _).symm
  entire _ := contDiff_const

variable (F : I → Slot B) (L : Multiplier B)

def total (a : Lattice B) (z : Ambient B) := L.value a z • transition F a z

omit [DecidableEq I] in
theorem zero (z : Ambient B) : total F L 0 z = 1 := by
  rw [total,L.zero,one_smul,identity]

theorem plus (a b : Lattice B) (z : Ambient B) :
    total F L (a+b) z = total F L a (z+embed b)*total F L b z := by
  rw [total,total,total,L.product,law,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem analyticTotal (a : Lattice B) :
    ContDiff ℂ ω (fun z => operator (total F L a z)) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_pi.mpr
  intro i
  simp only [eval,total,Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul]
  exact ContDiff.sum fun j _ => ((L.entire a).mul (analyticProduct F a i j)).mul contDiff_const

def compare (i j x : Base B) := operator (total F L (change i j x) (chart i x))

theorem compareAnalytic (i j : Base B) :
    ContMDiffOn 𝓘(ℂ,Ambient B) 𝓘(ℂ,Op I) ω (compare F L i j) (domain i j) := by
  intro x h
  apply ContMDiffAt.contMDiffWithinAt
  have a := (analyticTotal F L (change i j x)).contMDiff.contMDiffAt.comp x
     (chartAnalytic i h.1)
  apply a.congr_of_eventuallyEq
  filter_upwards [constant h] with y e
  simp only [compare,e,Function.comp_apply]

def bundle : VectorBundleCore ℂ (Base B) (Column I) (Base B) where
  baseSet i := (chart i).source
  isOpen_baseSet i := (chart i).open_source
  indexAt x := x
  mem_baseSet_at x := central x
  coordChange := compare F L
  coordChange_self i _x h u := by rw [compare,centralChange h,zero,eval,Matrix.one_mulVec]
  continuousOn_coordChange i j := (compareAnalytic F L i j).continuousOn
  coordChange_comp i j k x h u := by
    have a : x ∈ domain i j := h.1
    have b : x ∈ (chart k).source := h.2
    rw [compare,compare,compare,←composed a b,plus,moving a,add_sub_cancel,
        eval,eval,eval,Matrix.mulVec_mulVec]

scoped instance smooth : (bundle F L).IsContMDiff 𝓘(ℂ,Ambient B) ω := ⟨compareAnalytic F L⟩

theorem vector : ContMDiffVectorBundle ω (Column I) (bundle F L).Fiber 𝓘(ℂ,Ambient B) := by
  infer_instance

theorem dimension (x : Base B) : Module.finrank ℂ ((bundle F L).Fiber x) =
    2^Fintype.card I := by
  change Module.finrank ℂ (Bits I → ℂ) = _
  simp [Bits]

end
end KSOuter.Atlas