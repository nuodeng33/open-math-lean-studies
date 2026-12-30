import KSFinalLKernel

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def B (d : ℚ) : LinearMap.BilinForm ℚ Vec8 where
  toFun x :=
    { toFun := formQ d x
      map_add' := by intro u v;rw [formQ,map_add,pairRight];rfl
      map_smul' := by intro t v;rw [formQ,map_smul,pairScaleRight];rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change formQ d (x+y) v = formQ d x v + formQ d y v
    rw [formQ,map_add,pairAdd]
    rfl
  map_smul' t x := by
    apply LinearMap.ext
    intro v
    change formQ d (t • x) v = t * formQ d x v
    rw [formQ,map_smul,pairScale]
    rfl

theorem B_symm (d : ℚ) : (B d).IsSymm := ⟨fun _ _ => pairComm _ _⟩

theorem B_axis (d : ℚ) (i : Fin 8) (v : Vec8) :
    B d (axis ℚ i) v = nuV d i * v i := by
  change KSFull.pairing (vecQ d (axis ℚ i)) (vecQ d v) = _
  rw [vecQ_axis,KSFull.pairing]
  change (eV d i * ∑ j, v j • eV d j).trace / 32 = _
  rw [Finset.mul_sum,Matrix.trace_sum,Finset.sum_div]
  have he (j) : (eV d i * eV d j).trace / 32 = if i=j then nuV d i else 0 := pairV d i j
  simp only [mul_smul_comm,Matrix.trace_smul,smul_eq_mul,mul_div_assoc,
    he,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact mul_comm _ _

theorem B_separates (hd : d≠0) : (B d).SeparatingLeft := by
  intro x h
  funext i
  have hh := h (axis ℚ i)
  rw [(B_symm d).eq,B_axis] at hh
  exact (mul_eq_zero.mp hh).resolve_left (nuV_ne hd i)

theorem decompose8 {L : Type} [Field L] [CharZero L] (x : Fin 8 → L) :
    ∑ i, x i • axis L i = x := by
  funext j
  simp [axis,Pi.single_apply,mul_ite]

theorem B_formula (d : ℚ) (x y : Vec8) :
    B d x y = ∑ i, x i * y i * nuV d i := by
  conv_lhs => rw [← decompose8 x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,B_axis,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem B_cast (d : ℚ) (x y : Vec8) :
    vDot ℝ d (cast8 x) (cast8 y) = (B d x y:ℝ) := by
  rw [B_formula,← dot_actual]
  simp only [cast8,Rat.cast_sum,Rat.cast_mul]

theorem orthogonal_four (d : ℚ) (U : Submodule ℚ Vec8)
    (h : 4 ≤ Module.finrank ℚ U) (hn : ((B d).restrict U).SeparatingLeft) :
    ∃ v : Fin 4 → Vec8, (∀ i, v i ∈ U) ∧ (∀ i, B d (v i) (v i) ≠ 0) ∧
      (∀ i j, i≠j → B d (v i) (v j)=0) := by
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B:=(B d).restrict U) ⟨fun x y => (B_symm d).eq x y⟩
  refine ⟨fun i => (b (i.castLE h)).val,fun _ => Subtype.property _,?_,?_⟩
  · exact fun i => hb.not_isOrtho_basis_self_of_separatingLeft hn (i.castLE h)
  · intro i j hij
    exact hb (fun e => hij (Fin.castLE_injective h e))

theorem ker_perp (F : FamilyData K d) {v : Vec8} (h : v∈LinearMap.ker F.conditions)
    (i : I) : vDot ℝ d (F.x i) (cast8 v)=0 ∧ vDot ℝ d (F.y i) (cast8 v)=0 := by
  have h0 := LinearMap.mem_ker.mp h
  constructor
  · rw [← dotS_val (K i).toSubalgebra.toSubmodule _ _ (F.left i)]
    exact congrArg (fun w : Bundle K × Bundle K => (w.1 i).val) h0
  · rw [← dotS_val (K i).toSubalgebra.toSubmodule _ _ (F.right i)]
    exact congrArg (fun w : Bundle K × Bundle K => (w.2 i).val) h0

theorem ker_regular [Nonempty I] (hd : 0<d) (F : FamilyData K d) :
    ((B d).restrict (LinearMap.ker F.conditions)).SeparatingLeft := by
  intro v h
  obtain ⟨i⟩ := ‹Nonempty I›
  have hh : B d v.val v.val=0 := h v
  have hz : vDot ℝ d (cast8 v.val) (cast8 v.val) = 0 := by rw [B_cast,hh,Rat.cast_zero]
  obtain ⟨ha,hb⟩ := ker_perp F v.property i
  have ht := null_no hd (F.x i) (F.y i) (cast8 v.val) (F.norm_left i) (F.norm_right i)
    (F.orthogonal i) ha hb hz
  apply Subtype.ext
  funext j
  have hj := congrFun ht j
  change (v.val j:ℝ) = 0 at hj
  exact Rat.cast_eq_zero.mp hj

end Low
end
end KSFinal
