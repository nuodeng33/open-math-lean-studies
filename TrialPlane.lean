module

public import TrialForce
public import FiniteDecision
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}

abbrev D := Dir (Ambient 2)

theorem planar_coordinates_unit (x y : ℝ) (h : x^2 + y^2 = 1) :
    (WithLp.toLp ((2 : ℕ) : ENNReal) ![x,y] : Ambient 2) ∈ (Metric.sphere (0 : Ambient 2) 1 : Set (Ambient 2)) := by
    change (WithLp.toLp 2 ![x,y] : Ambient 2) ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere,dist_zero_right]
    have hs := real_inner_self_eq_norm_sq (WithLp.toLp 2 ![x,y] : Ambient 2)
    rw [Algebraic.euclidean_product,Fin.sum_univ_two] at hs
    change x*x+y*y = ‖(WithLp.toLp 2 ![x,y] : Ambient 2)‖^2 at hs
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x,y] : Ambient 2)]
def planar (x y : ℝ) (h : x^2 + y^2 = 1) : D :=
  ⟨WithLp.toLp ((2 : ℕ) : ENNReal) ![x,y], planar_coordinates_unit x y h⟩

@[simp] theorem planar_zero (x y h) : (planar x y h:Ambient 2) 0 = x := rfl
@[simp] theorem planar_one (x y h) : (planar x y h:Ambient 2) 1 = y := rfl

theorem dot (x y z t h k) : ⟪(planar x y h:Ambient 2),(planar z t k:Ambient 2)⟫ =
    x*z+y*t := by rw [Algebraic.euclidean_product,Fin.sum_univ_two]; rfl

def xray : D := planar 1 0 (by norm_num)
def yray : D := planar 0 1 (by norm_num)

theorem coordinates {u w : D} {ε : ℝ} (h : ‖(u:Ambient 2)-(w:Ambient 2)‖ < ε)
    (i : Fin 2) : |(u:Ambient 2) i - (w:Ambient 2) i| < ε := by
  let A := (u:Ambient 2)-(w:Ambient 2)
  have e : A 0 * A 0 + A 1 * A 1 = ‖A‖^2 := by
    rw [← real_inner_self_eq_norm_sq,Algebraic.euclidean_product,Fin.sum_univ_two]
  have hi : |A i| ≤ ‖A‖ := by
    fin_cases i <;> [change |A 0| ≤ ‖A‖; change |A 1| ≤ ‖A‖] <;>
      nlinarith [sq_abs (A 0),sq_abs (A 1),sq_nonneg (A 0),sq_nonneg (A 1),norm_nonneg A]
  exact hi.trans_lt h


theorem gram_injective {c : ℝ} (hc : c < 1)
    (h : ∀ i j, i ≠ j → ⟪(V i:Ambient n),(V j:Ambient n)⟫ ≤ c) :
    Function.Injective V := by
  intro i j hij
  by_contra hn
  have ht := h i j hn
  rw [hij,real_inner_self_eq_norm_sq,unit_norm,one_pow] at ht
  exact hc.not_ge ht

theorem merge_of_exact {δ ε : ℝ} {u v w : D} {a b : ℝ} (he : 0 ≤ ε)
    (ha : δ ≤ a) (hb : δ ≤ b) (ht : (w:Ambient 2) = a • (u:Ambient 2) + b • (v:Ambient 2))
    (hu : ⟪(w:Ambient 2),(u:Ambient 2)⟫ ≤ 1-δ)
    (hv : ⟪(w:Ambient 2),(v:Ambient 2)⟫ ≤ 1-δ) : Merges u v w ε δ := by
  exact ⟨⟨a,b,ha,hb,by rw [← ht,dist_self]; exact he⟩,hu,hv⟩

theorem exact_occupation (hl : 0 < lam) (hl' : lam < 1)
    (τ : Equiv.Perm (Fin m)) (ht : ∀ i, U (τ i) = V i) (i : Fin m) :
    Live lam (law T V) U (τ i) := by
  have hh := (high_single (U:=U) (y := (V i:Ambient n)) hl (by simpa using hl') (τ i)
    (by simp [ht,direction])).1
  refine (discrete_live (obs T V) (table T) U _).mpr
    ⟨.inl i,by rw [point]; exact T.apos,_,hh,?_⟩
  simpa using sub_pos.mpr hl'

end Trials
end Dictionary
