import SupportMenu
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases

open StructureCompetition Set Filter Topology Module
noncomputable section
namespace SupportChoice

variable {I A : Type} [Fintype I] [DecidableEq I]

abbrev Vec (I : Type) [Fintype I] := EuclideanSpace ℂ I

def test (I : Type) [Fintype I] : Set (Vec I) :=
  Metric.sphere 0 1 ∩ ⋂ i : I, {v | (v i).im = 0}

omit [DecidableEq I] in
theorem test_compact : IsCompact (test I) :=
  (isCompact_sphere _ _).inter_right (isClosed_iInter fun i =>
    isClosed_eq (Complex.continuous_im.comp
      (PiLp.continuous_apply 2 (fun _ : I => ℂ) i)) continuous_const)

def liftProb (p : I → ℝ) : Vec I :=
  WithLp.toLp 2 (fun i => (Real.sqrt (p i) : ℂ))

omit [DecidableEq I] in
theorem lift_sq {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (i : I) :
    ‖liftProb p i‖ ^ 2 = p i := by
  simp [liftProb, Real.norm_eq_abs, Real.sq_sqrt (hp i)]

omit [DecidableEq I] in
theorem lift_test {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    liftProb p ∈ test I := by
  refine ⟨?_, mem_iInter.mpr fun i => ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    have e := EuclideanSpace.norm_sq_eq (liftProb p)
    rw [Finset.sum_congr rfl (fun i _ => lift_sq hp i),hs] at e
    nlinarith [norm_nonneg (liftProb p)]
  · simp [liftProb]

omit [DecidableEq I] in
theorem test_nonempty [Nonempty I] : (test I).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨_, lift_test (p := fun k => if k = i then 1 else 0)
    (fun k => by split <;> norm_num) (by simp)⟩

def face (s : Finset I) : Set (Vec I) := {x | ∀ i, i ∉ s → x i = 0}

def miss (s : Finset I) (p : I → ℝ) : ℝ :=
  ∑ i, if i ∈ s then 0 else p i

def weights (x : Vec I) (i : I) : ℝ := ‖x i‖ ^ 2

omit [DecidableEq I] in
theorem sum_weights {x : Vec I} (hx : x ∈ test I) : ∑ i, weights x i = 1 := by
  have h := hx.1
  rw [Metric.mem_sphere, dist_zero_right] at h
  unfold weights
  rw [← EuclideanSpace.norm_sq_eq,h,one_pow]

omit [DecidableEq I] in
theorem face_ne (s : Finset I) : (face s).Nonempty :=
  ⟨0, fun _ _ => rfl⟩

theorem exact_distance (s : Finset I) (x : Vec I) :
    Metric.infDist x (face s) = Real.sqrt (miss s (weights x)) := by
  apply le_antisymm
  · let y : Vec I := WithLp.toLp 2 (fun i => if i ∈ s then x i else 0)
    have hy : y ∈ face s := fun i hi => by simp [y, hi]
    refine (Metric.infDist_le_dist_of_mem hy).trans (Real.le_sqrt_of_sq_le ?_)
    rw [EuclideanSpace.dist_sq_eq]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [y,hi,weights]
  · apply (Metric.le_infDist (face_ne s)).mpr
    intro y hy
    refine Real.sqrt_le_iff.mpr ⟨dist_nonneg,?_⟩
    rw [EuclideanSpace.dist_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]; exact sq_nonneg _
    · rw [ite_eq_right hi, hy i hi, dist_zero_right]; exact le_rfl

variable (M : A → Finset I)

theorem exact_score (a : A) (x : Vec I) :
    strategyErr (fun a => face (M a)) a x = Real.sqrt (miss (M a) (weights x)) := by
  rw [strategyErr_eq_infDist_S, exact_distance]

def faceScore (j : ℕ) : ℝ := W (fun a => face (M a)) (test I) j

theorem score_lower [Nonempty A] {j : ℕ} {r : ℝ} (hj : 1 ≤ j)
    (bad : ∀ T : Finset A, T.Nonempty → T.card ≤ j →
      ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        ∀ a ∈ T, r ≤ miss (M a) p) :
    Real.sqrt r ≤ faceScore M j := by
  apply le_csInf (W_set_nonempty _ _ hj)
  rintro z ⟨T,hT,hjT,rfl⟩
  obtain ⟨p,hp,hs,hbad⟩ := bad T hT hjT
  apply le_trans _ (menuPointErr_le_menuErr _ test_compact T hT (lift_test hp hs))
  apply Finset.le_inf'
  intro a ha
  have hh : weights (liftProb p) = p := funext (lift_sq hp)
  rw [exact_score,hh]
  exact Real.sqrt_le_sqrt (hbad a ha)

def missCount (T : Finset A) (i : I) := (T.filter fun a => i ∉ M a).card

theorem score_upper [Nonempty I] {j : ℕ} {r : ℝ}
    (T : Finset A) (hT : T.Nonempty) (hj : T.card ≤ j)
    (good : ∀ i : I, (missCount M T i : ℝ) ≤ T.card * r) :
    faceScore M j ≤ Real.sqrt r := by
  refine (W_le_menuErr (fun a => face (M a)) (test_compact (I := I)) test_nonempty T hT hj).trans ?_
  refine (menuErr_le_iff (fun a => face (M a)) (test_nonempty (I := I)) T hT (Real.sqrt r) test_compact).mpr ?_
  intro x hx
  have h : ∑ a ∈ T, miss (M a) (weights x) ≤ ∑ _a ∈ T, r := by
    unfold miss
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
    calc
      _ = ∑ i, (missCount M T i : ℝ) * weights x i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold missCount
        rw [← Finset.sum_boole,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        by_cases hc : i ∈ M a <;> simp [hc]
      _ ≤ ∑ i, (T.card * r) * weights x i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (good i) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,sum_weights hx,mul_one]
  obtain ⟨a,ha,hg⟩ : ∃ a ∈ T, miss (M a) (weights x) ≤ r := by
    by_contra! hgt
    exact (not_lt.mpr h) (Finset.sum_lt_sum_of_nonempty hT hgt)
  apply (Finset.inf'_le (f := fun b => strategyErr (fun a => face (M a)) b x) ha).trans
  rw [exact_score]
  exact Real.sqrt_le_sqrt hg

end SupportChoice
