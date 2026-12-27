import CrossingReadout
import GaugeAnalytic

/-! The ordinary chart is onto the full 45-dimensional space of local
parameters. The four low cubic directions move only the last factor. -/
namespace MF25.OrdinaryGauge
open StructureCompetition Physical45 Transition45 Polynomial IsolatedGaps
open MF25.Crossing44 Filter Topology
open scoped Polynomial
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

def pulled (y : Center) (τ : ℝ) (_ht : τ ≠ 0) (P : Ambient) : Along × Transition45.Shape :=
  Transition45.coordinates (backward y τ P)
def pushed (y : Center) (τ : ℝ) (a : Along × Transition45.Shape) : Ambient :=
  forward y τ (Transition45.coordinates.symm a)

variable (y : Center) {τ : ℝ}

theorem pulled_pushed (ht : τ ≠ 0) (a : Along × Transition45.Shape) :
    pulled y τ ht (pushed y τ a) = a := by
  rw [pulled,pushed,inverse_forward _ ht,Transition45.coordinates.apply_symm_apply]

theorem pushed_pulled (ht : τ ≠ 0) {P : Ambient} (hp : 0 < P 44) :
    pushed y τ (pulled y τ ht P) = P := by
  rw [pulled,pushed,Transition45.coordinates.symm_apply_apply,forward_inverse _ ht _ hp]

theorem pushed_positive (τ : ℝ) (a : Along × Transition45.Shape) :
    0 < pushed y τ a 44 := by
  rw [pushed,(forward_pair ..).1]
  exact Real.exp_pos _

theorem pulled_analytic (ht : τ ≠ 0) {P : Ambient} (hp : 0 < P 44) :
    AnalyticAt ℝ (pulled y τ ht) P :=
  (Transition45.coordinates.analyticAt _).comp (analytic_backward y ht hp)

theorem pushed_analytic (τ : ℝ) (a : Along × Transition45.Shape) :
    AnalyticAt ℝ (pushed y τ) a :=
  (analytic_forward y τ _).comp (Transition45.coordinates.symm.analyticAt _)

def ordinaryHomeo (ht : τ ≠ 0) : OpenPartialHomeomorph Ambient (Along × Transition45.Shape) where
  toFun := pulled y τ ht
  invFun := pushed y τ
  source := {P | 0 < P 44}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' a _ := pushed_positive y τ a
  left_inv' _ hp := pushed_pulled y ht hp
  right_inv' a _ := pulled_pushed y ht a
  open_source := isOpen_lt continuous_const (continuous_apply _)
  open_target := isOpen_univ
  continuousOn_toFun _ hp := (pulled_analytic y ht hp).continuousAt.continuousWithinAt
  continuousOn_invFun a _ := (pushed_analytic y τ a).continuousAt.continuousWithinAt

theorem read_active (τ : ℝ) (P : Ambient) :
    (ordinary_split (backward y τ P)).2 = active y.a y.b y.c τ (reduced P) := by
  funext i
  have hi : (Transition45.slot i).val < 43 := Nat.lt_succ_of_le (slot_bounds i).2.1
  rw [ordinary_active,backward,ite_eq_left hi,map_sub,sub_div]
  have hv := congrFun (y.active_origin τ) i
  change active y.a y.b y.c τ (reduced P) i - active y.a y.b y.c τ y.origin i = _
  rw [hv,Pi.zero_apply,sub_zero]

theorem read_slots (ht : τ ≠ 0) (P : Ambient) :
    ((pulled y τ ht P).1.2,(pulled y τ ht P).2) =
    active_split (active y.a y.b y.c τ (reduced P)) := by
  rw [← read_active]
  rfl

theorem cross_high (τ : ℝ) (w : Cubic) :
    crossCoeff y τ w 44 = 1 ∧ crossCoeff y τ w 43 = 0 := by
  have high := y.origin_high
  change (IsolatedGaps.coordinates 45 y.origin 44 + τ^3 * y.put w 44 = 1) ∧
    (IsolatedGaps.coordinates 45 y.origin 43 + τ^3 * y.put w 43 = 0)
  rw [y.put_high w 44 (by decide),y.put_high w 43 (by decide),mul_zero,add_zero,add_zero]
  exact high

theorem reduced_cross (τ : ℝ) (w : Cubic) :
    reduced (crossCoeff y τ w) = ordinaryCross y τ w := by
  obtain ⟨hi,lo⟩ := cross_high y τ w
  rw [reduced,make_cross,translation,hi,lo,neg_zero,zero_div,taylor_zero,inv_one,one_smul]

theorem free_cross (τ : ℝ) (w : Cubic) :
    (ordinary_split (backward y τ (crossCoeff y τ w))).1 = 0 := by
  have eq (k : ℕ) :
      entry y.a y.b y.c k (reduced (crossCoeff y τ w) - y.origin) =
        τ^3 * (if h : k % 4 = 3 ∧ k / 4 < 10 then w ⟨k/4,h.2⟩ else 0) := by
    rw [reduced_cross,ordinaryCross,add_sub_cancel_left,map_smul,smul_eq_mul,put_entry]
  obtain ⟨hi,lo⟩ := cross_high y τ w
  funext i
  change backward y τ (crossCoeff y τ w) (freeSlot i) = 0
  unfold backward
  rw [eq]
  fin_cases i <;> norm_num [freeSlot,translation,hi,lo]

theorem pulled_edge (ht : τ ≠ 0) (w : Cubic) (x : Transition45.Shape) :
    pulled y τ ht (edge y τ w x) = (along0 w,x) := by
  have he := read_slots y ht (edge y τ w x)
  rw [edge,reduced_cross,cross_active y ht,nil_split] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext (Prod.ext (free_cross y τ (layer w x)) h₁) h₂

theorem pushed_edge (ht : τ ≠ 0) (w : Cubic) (x : Transition45.Shape) :
    pushed y τ (along0 w,x) = edge y τ w x := by
  have hp : 0 < edge y τ w x 44 := by rw [edge,(cross_high ..).1]; exact zero_lt_one
  rw [← pulled_edge y ht w x,pushed_pulled y ht hp]

theorem push_program (ht : τ ≠ 0) (a : Along × Transition45.Shape)
    (z : Marks45.Chart) (hs : Marks45.Strict z)
    (hz : Marks45.model (y.tableAt τ) z = active_split.symm (a.1.2,a.2)) :
    (make (pushed y τ a)).natDegree = 44 ∧
    ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ make (pushed y τ a) ∈ R := by
  have hread := read_slots y ht (pushed y τ a)
  rw [pulled_pushed] at hread
  refine ordinary_program (y:=y) (z:=z) ht (pushed_positive y τ a).ne' ⟨hs,?_⟩
  rw [hz,hread,active_split.symm_apply_apply]

#print axioms ordinaryHomeo
#print axioms pulled_edge
#print axioms pushed_edge
#print axioms push_program
end
end MF25.OrdinaryGauge
