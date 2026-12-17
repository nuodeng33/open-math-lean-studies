module

public import MAISO6Full
public import MAISO6Regular

@[expose] public section

/-! A p³-dimensional readout translation; the whole parameter loss
sublevel projects into a translate of a small full-dimensional box. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory Metric Set Matrix
open scoped ENNReal
variable {p : ℕ} {J : Type}
abbrev Coord (p : ℕ) := Fin (p^2) × Fin p
abbrev Probe (p : ℕ) := Coord p → ℝ

def readOp (r : Bundle J (p^2) p) (c : Cols (p^2) p) (w : Params J p) :
    Probe p →ₗ[ℝ] Probe p :=
  Matrix.toLin' (blockDiagonal (fun k => (tile (keyed (r k) w) c)ᵀ))

theorem readOp_apply (r : Bundle J (p^2) p) (c : Cols (p^2) p)
    (w : Params J p) (t : Probe p) (a : Fin (p^2)) (k : Fin p) :
    readOp r c w t (a,k) =
      ∑ i, hidden w (r k i) (c a).1 (c a).2 * t (i,k) := by
  simp [readOp,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply',ite_mul,tile,keyed,features,square,pre,inputs,hidden]

theorem invpow_prod {I : Type} (α : ℝ) (f : I → ℝ) (s : Finset I) :
    invpow α (∏ i ∈ s, f i) = ∏ i ∈ s, invpow α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [invpow]
  | @insert a s ha ih => rw [Finset.prod_insert ha,invpow_mul,ih,Finset.prod_insert ha]

theorem readOp_mass (α : ℝ) (r : Bundle J (p^2) p) (c : Cols (p^2) p) (w : Params J p) :
    invpow α (LinearMap.det (readOp r c w)) = mass α r c w := by
  rw [readOp,LinearMap.det_toLin',Matrix.det_blockDiagonal,invpow_prod]
  simp only [Matrix.det_transpose,mass,weight,minor]

variable [DecidableEq J]
def pushRead (r : Bundle J (p^2) p) (t : Probe p) : Params J p :=
  fun j => (0,0,fun k => ∑ i, if j = r k i then t (i,k) else 0)

theorem pushRead_cont (r : Bundle J (p^2) p) : Continuous (pushRead r) := by
  unfold pushRead
  apply continuous_pi
  intro j
  refine continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun k => ?_))
  apply continuous_finsetSum
  intro i _
  by_cases h : j = r k i <;> simp only [h,if_true,if_false] <;> fun_prop

theorem pushRead_zero (r : Bundle J (p^2) p) : pushRead r 0 = 0 := by
  ext j <;> simp [pushRead]

variable [Fintype J]

theorem shift_read (r : Bundle J (p^2) p) (c : Cols (p^2) p)
    (w : Params J p) (t : Probe p) (a : Fin (p^2)) (k : Fin p) :
    output (w + pushRead r t) (c a).1 (c a).2 k =
      output w (c a).1 (c a).2 k + readOp r c w t (a,k) := by
  rw [readOp_apply]
  simp only [output,contribution,hidden,pushRead,Pi.add_apply,Prod.fst_add,Prod.snd_add,
    Pi.zero_apply,add_zero,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_ite,mul_zero]
  congr 1
  rw [Finset.sum_comm]
  simp

variable [NeZero p]
def aim (c : Cols (p^2) p) (w : Params J p) : Probe p :=
  fun a => target (c a.1).1 (c a.1).2 a.2 - output w (c a.1).1 (c a.1).2 a.2

theorem read_localizes (r : Bundle J (p^2) p) (c : Cols (p^2) p)
    (w : Params J p) (t : Probe p) {ε : ℝ} (he : 0 < ε) (h : loss (w + pushRead r t) < ε) :
    t ∈ readOp r c w ⁻¹' ball (aim c w) (2*(p:ℝ)*√ε) := by
  have hp : 0 < 2*(p:ℝ)*√ε := by have := NeZero.pos p; positivity
  have hg := near_of_loss he h
  rw [mem_preimage,mem_ball,dist_eq_norm,pi_norm_lt_iff hp]
  rintro ⟨a,k⟩
  simp only [pi_norm_lt_iff hp,Pi.sub_apply] at hg
  specialize hg (c a).1 (c a).2 k
  rw [shift_read r c] at hg
  rw [Pi.sub_apply,aim]
  dsimp
  rw [sub_sub_eq_add_sub,add_comm]
  exact hg

#print axioms readOp_mass
#print axioms read_localizes
end
end MAIS.O6
