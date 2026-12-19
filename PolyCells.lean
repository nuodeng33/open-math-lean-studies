module

public import Gram
public import Population

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

open Matrix
abbrev Gate (m : ℕ) := Σ J : Finset (Fin m), J ⊕ Fin m

def gate (lam : ℝ) (U : Dict E m) (g : Gate m) (y : E) : ℝ :=
  match g with
  | ⟨J,.inl j⟩ => weights lam y U J j
  | ⟨J,.inr j⟩ => lam - ⟪y - synth U J (weights lam y U J),(U j:E)⟫

theorem weight_affine (lam : ℝ) (U : Dict E m) (J : Finset (Fin m)) (j : J)
    (a b : ℝ) (h : a+b=1) (x y : E) :
    weights lam (a • x + b • y) U J j = a * weights lam x U J j + b * weights lam y U J j := by
  simp only [weights,mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [rhs,inner_add_right,real_inner_smul_right]
  linear_combination (gram U J)⁻¹ j k * lam * h

theorem gate_affine (lam : ℝ) (U : Dict E m) (g : Gate m)
    (a b : ℝ) (h : a+b=1) (x y : E) :
    gate lam U g (a • x + b • y) = a * gate lam U g x + b * gate lam U g y := by
  rcases g with ⟨J,j|j⟩
  · exact weight_affine _ _ _ _ _ _ h _ _
  have hs : synth U J (weights lam (a • x + b • y) U J) =
      a • synth U J (weights lam x U J) + b • synth U J (weights lam y U J) := by
    simp only [synth,weight_affine lam U J _ a b h,add_smul,mul_smul,Finset.smul_sum,
      Finset.sum_add_distrib]
  simp only [gate,hs,inner_sub_left,inner_add_left,real_inner_smul_left]
  linear_combination -lam * h

theorem gate_cont (lam : ℝ) (U : Dict E m) (g : Gate m) :
    Continuous (gate lam U g) := by
  have hw (J : Finset (Fin m)) (j : J) : Continuous fun y => weights lam y U J j := by
    unfold weights Matrix.mulVec dotProduct rhs
    fun_prop
  rcases g with ⟨J,j|j⟩
  · exact hw J j
  have hs : Continuous fun y => synth U J (weights lam y U J) := by
    unfold synth
    exact continuous_finsetSum _ fun i _ => (hw J i).smul continuous_const
  change Continuous fun y => lam - ⟪y - synth U J (weights lam y U J),(U j:E)⟫
  exact continuous_const.sub ((continuous_id.sub hs).inner continuous_const)

abbrev Pattern (m : ℕ) := Gate m → Bool

def cell (lam : ℝ) (U : Dict E m) (p : Pattern m) : Set E :=
  {y | ∀ g, p g = true ↔ 0 ≤ gate lam U g y}

theorem cell_unique (lam : ℝ) (U : Dict E m) (y : E) : ∃! p, y ∈ cell lam U p := by
  refine ⟨fun g => decide (0 ≤ gate lam U g y),fun _ => by simp,fun p hp => ?_⟩
  funext g
  apply Bool.eq_iff_iff.mpr
  simpa using hp g

theorem cell_stable {p : Pattern m} {x : E} (hx : x ∈ cell lam U p)
    (hy : y ∈ cell lam U p) {J : Finset (Fin m)} (ha : Accept lam x U J) :
    Accept lam y U J := by
  have h (g) : 0 ≤ gate lam U g x → 0 ≤ gate lam U g y :=
    fun hg => (hy g).mp ((hx g).mpr hg)
  exact ⟨ha.1,fun j => h ⟨J,.inl j⟩ (ha.2.1 j),
    fun j => sub_nonneg.mp (h ⟨J,.inr j⟩ (sub_nonneg.mpr (ha.2.2 j)))⟩

theorem choose_support (hl : 0 < lam) (U : Dict E m) :
    ∃ J : Pattern m → Finset (Fin m), ∀ p, ∀ y ∈ cell lam U p, Accept lam y U (J p) := by
  classical
  have hh (p : Pattern m) : ∃ J, ∀ y ∈ cell lam U p, Accept lam y U J := by
    by_cases hp : (cell lam U p).Nonempty
    · obtain ⟨x,hx⟩ := hp
      obtain ⟨J,hJ⟩ := accept_exists hl x U
      exact ⟨J,fun _ hy => cell_stable hx hy hJ⟩
    exact ⟨∅,fun y hy => (hp ⟨y,hy⟩).elim⟩
  exact Classical.axiomOfChoice hh

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem cell_meas (lam : ℝ) (U : Dict E m) (p : Pattern m) :
    MeasurableSet (cell lam U p) := by
  unfold cell
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro g
  have hm : MeasurableSet {y | 0 ≤ gate lam U g y} :=
    (isClosed_le continuous_const (gate_cont lam U g)).measurableSet
  cases hg : p g
  · simpa only [Bool.false_eq_true,false_iff] using
      (show MeasurableSet {y | ¬0 ≤ gate lam U g y} from hm.compl)
  · simpa only [true_iff] using hm

theorem truncated_moments (hl : 0 < lam) (hm : Moment μ) (U : Dict E m) :
    ∃ J : Pattern m → Finset (Fin m), (∀ p, ∀ y ∈ cell lam U p, Accept lam y U (J p)) ∧
      objective lam μ U = ∑ p, ∫ y in cell lam U p, (‖y‖^2 - correction lam y U (J p))/2 ∂μ := by
  classical
  obtain ⟨J,hJ⟩ := choose_support hl U
  refine ⟨J,hJ,?_⟩
  let f := fun p => (cell lam U p).indicator (fun y => loss lam y U)
  have he (y) : loss lam y U = ∑ p, f p y := by
    obtain ⟨p,hp,hu⟩ := cell_unique lam U y
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · exact (indicator_of_mem hp (fun y => loss lam y U)).symm
    exact fun q _ hn => indicator_of_notMem (fun h => hn (hu q h)) _
  have hi (p : Pattern m) (_ : p ∈ Finset.univ) : Integrable (f p) μ :=
    (integrable_loss hl hm U).indicator (cell_meas lam U p)
  unfold objective
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold f
  rw [integral_indicator (cell_meas lam U p)]
  exact setIntegral_congr_fun (cell_meas lam U p) (fun y hy => accept_value hl (hJ p y hy))

#print axioms gate_affine
#print axioms truncated_moments
end Dictionary
