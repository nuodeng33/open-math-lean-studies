import StructureCompetition.Physical45.PhysicalRoot

/-! Undo the true leading multiplier and translation in standard coordinates.
A solution of the 39 remaining equations produces a seven-product evaluation. -/
namespace MF25.OrdinaryGauge
open StructureCompetition Physical45 Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 550000

def translation (P : Ambient) : ℝ := -(P 43) / (44 * P 44)

def reduced (P : Ambient) : ℝ[X] :=
  (P 44)⁻¹ • taylor (translation P) (make P)

theorem reduced_head (P : Ambient) (hp : P 44 ≠ 0) :
    (reduced P).natDegree ≤ 44 ∧ (reduced P).coeff 44 = 1 ∧
    (reduced P).coeff 43 = 0 := by
  have hP : (make P).natDegree ≤ 44 := make_height P
  refine ⟨(natDegree_smul_le ..).trans ((natDegree_taylor ..).trans_le hP),?_⟩
  obtain ⟨hi,lo⟩ := top_shift hP (translation P)
  have h44 : (make P).coeff 44 = P 44 := make_get _ (44 : Fin 45)
  have h43 : (make P).coeff 43 = P 43 := make_get _ (43 : Fin 45)
  rw [reduced,smul_eq_C_mul,coeff_C_mul,hi,h44,coeff_C_mul,lo,h44,h43,
    inv_mul_cancel₀ hp]
  refine ⟨rfl,?_⟩
  rw [translation]
  field_simp
  ring

theorem undo_reduced (P : Ambient) (hp : P 44 ≠ 0) :
    taylor (-translation P) (C (P 44) * reduced P) = make P := by
  rw [reduced,←smul_eq_C_mul,smul_inv_smul₀ hp,taylor_taylor]
  simp

def Fitted (y : Center) (τ : ℝ) (P : Ambient) (z : Marks45.Chart) : Prop :=
  Marks45.Strict z ∧
  Marks45.model (y.tableAt τ) z = active y.a y.b y.c τ (reduced P)

theorem ordinary_program {y : Center} {τ : ℝ} (ht : τ ≠ 0)
    {P : Ambient} (hp : P 44 ≠ 0) {z : Marks45.Chart} (hz : Fitted y τ P z) :
    (make P).natDegree = 44 ∧
    ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ make P ∈ R := by
  obtain ⟨strict,eq⟩ := hz
  rw [Center.tableAt,Marks45.model_physical _ _ _ ht] at eq
  let Q := Marks45.output y.t (C τ*X) z
  have hd : Marks45.Head 44 Q := (Marks45.physical_inputs y.a y.b y.c τ).full z
  obtain ⟨bd,hi,lo⟩ := reduced_head P hp
  have sub := top_difference bd hd.cap (hi.trans hd.first.symm) (lo.trans hd.zero.symm)
  have free := (active_iff y.a y.b y.c ht sub).mp eq.symm
  have true_value : Marks45.restore y.t (C τ*X) z (reduced P-Q) (P 44) (-translation P)
      = make P := by
    change taylor (-translation P) (C (P 44)*(Q+(reduced P-Q))) = make P
    rw [add_sub_cancel,undo_reduced P hp]
  rw [←true_value]
  exact Marks45.physical_restore y.a y.b y.c τ strict free hp _

#print axioms reduced_head
#print axioms undo_reduced
#print axioms ordinary_program
end
end MF25.OrdinaryGauge
