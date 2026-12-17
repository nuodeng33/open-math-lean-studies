module

public import MAISDecayBalance

@[expose] public section
/-! Lift-error and gauge controls. A single projection on the actual
range of the centered design handles all repeated and dependent cells. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Filter Topology Set Asymptotics
open scoped Classical

variable {J : Type} [Fintype J] {C : J → Cell} {r : ℝ}

def excess (C : J → Cell) (r : ℝ) (p : Plane J) :=
  restricted C r p - restricted C r (initial C)

def scale (C : J → Cell) (r : ℝ) (p : Plane J) := Real.sqrt (excess C r p)

theorem Balance.bounds (hb : Balance C r) (hc : ∀ j, (C j).Regular)
    (hr : 0 < r) (p : Plane J) :
    dataGap (scores C (initial C)) (scores C p) ≤ excess C r p ∧
    deviation C p p ≤ r⁻¹ * excess C r p := by
  unfold excess
  rw [hb.gap hc]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hr.le (deviation_nonneg C p)),
    (le_inv_mul_iff₀ hr).mpr (le_add_of_nonneg_left (dataGap_nonneg _ _))⟩

theorem Balance.control (hb : Balance C r) (hc : ∀ j, (C j).Regular) (hr : 0 < r) :
    ((fun p : Plane J => p.2.1) =O[𝓝 (initial C)] scale C r) ∧
    (residual C =O[𝓝 (initial C)] scale C r) ∧
    ((fun p a b => shifted (scores C (initial C) a b) (scores C p a b))
      =O[𝓝 (initial C)] scale C r) := by
  refine ⟨isBigO_pi.mpr fun j => ?_, isBigO_pi.mpr fun j => isBigO_pi.mpr fun c => ?_, ?_⟩
  · exact controlled_sq (inv_nonneg.mpr hr.le) (Eventually.of_forall fun p =>
      (deviation_bounds C p j).1.trans (hb.bounds hc hr p).2)
  · exact controlled_sq (inv_nonneg.mpr hr.le) (Eventually.of_forall fun p =>
      ((deviation_bounds C p j).2 c).trans (hb.bounds hc hr p).2)
  · exact gap_control ((scores_cont C).tendsto _) (Eventually.of_forall fun p =>
      (hb.bounds hc hr p).1)

def rays (C : J → Cell) : (J → ℝ) →L[ℝ] (J → S5 → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x j c => x j * (C j).d c
    map_add' := by intros; funext j c; simp [add_mul]
    map_smul' := by intros; funext j c; simp [mul_assoc] }

def gauge : Scores S5 →L[ℝ] Scores S5 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x a b c => x a b c - x a b 1
    map_add' := by intros; funext a b c; simp only [Pi.add_apply]; ring
    map_smul' := by intros; funext a b c; simp [mul_sub] }

def design (C : J → Cell) := (blocks C).comp (rays C)
def riseSq (C : J → Cell) (p : Plane J) (j : J) := p.1 j ^ 2 - (initial C).1 j ^ 2
def liftError (C : J → Cell) (p : Plane J) (j : J) (c : S5) := p.1 j * residual C p j c

theorem design_centered (hc : ∀ j, (C j).Regular) (z : J → ℝ) (a b : S5) :
    ∑ c, design C z a b c = 0 := by
  change ∑ c, ∑ j, (if (C j).A a ∧ (C j).B b then z j*(C j).d c else 0) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : (C j).A a ∧ (C j).B b
  · simp only [if_pos h,← Finset.mul_sum,Cell.d_sum (hc j),mul_zero]
  · simp [h]

theorem design_gauge (hc : ∀ j, (C j).Regular) {z : J → ℝ}
    (hz : gauge (design C z) = 0) : design C z = 0 := by
  funext a b c
  have h (d : S5) : design C z a b d = design C z a b 1 :=
    sub_eq_zero.mp (congrFun (congrFun (congrFun hz a) b) d)
  have hs := design_centered hc z a b
  rw [show (design C z a b) = fun _ => design C z a b 1 from funext h,
    Finset.sum_const, Finset.card_univ,order_s5,nsmul_eq_mul,Nat.cast_ofNat] at hs
  rw [h]
  exact (mul_eq_zero.mp hs).resolve_left (by norm_num)

theorem effective_formula (C : J → Cell) (p : Plane J) :
    effective p - effective (initial C) = rays C (riseSq C p) + liftError C p := by
  funext j c
  change p.1 j * p.2.2 j c - (2*(C j).h) * (C j).w c =
    (p.1 j^2-(2*(C j).h)^2)*(C j).d c+p.1 j*(p.2.2 j c-p.1 j*(C j).d c)
  unfold Cell.d Cell.w
  ring

theorem scores_formula (C : J → Cell) (p : Plane J) :
    scores C p - scores C (initial C) =
      design C (riseSq C p) + blocks C (liftError C p) := by
  unfold scores
  rw [← map_sub,effective_formula,map_add]
  rfl

theorem controlled_mul {X : Type*} {l : Filter X} {f g s : X → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : g =O[l] s) : (fun x => f x * g x) =O[l] s := by
  simpa only [one_mul] using (hf.isBigO_one ℝ).mul hg

theorem controlled_linear {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter X} {f : X → E} {s : X → ℝ}
    (T : E →L[ℝ] F) (hf : f =O[l] s) : (fun x => T (f x)) =O[l] s :=
  (IsBigO.of_bound ‖T‖ (Eventually.of_forall fun x => T.le_opNorm (f x))).trans hf

theorem Balance.design_control (hb : Balance C r) (hc : ∀ j, (C j).Regular) (hr : 0 < r) :
    (fun p => gauge (design C (riseSq C p))) =O[𝓝 (initial C)] scale C r := by
  obtain ⟨_, hw, hs⟩ := hb.control hc hr
  have hl : liftError C =O[𝓝 (initial C)] scale C r :=
    isBigO_pi.mpr fun j => isBigO_pi.mpr fun c =>
      controlled_mul ((by fun_prop : Continuous (fun p : Plane J => p.1 j)).tendsto _)
        (isBigO_pi.mp (isBigO_pi.mp hw j) c)
  apply (controlled_linear gauge (hs.sub (controlled_linear (blocks C) hl))).congr_left
  intro p
  simp only [map_sub]
  have hh : gauge (fun a b => shifted (scores C (initial C) a b) (scores C p a b)) =
      gauge (scores C p - scores C (initial C)) := by
    funext a b c
    change shifted (scores C (initial C) a b) (scores C p a b) c -
        shifted (scores C (initial C) a b) (scores C p a b) 1 =
       (scores C p a b c - scores C (initial C) a b c) -
       (scores C p a b 1 - scores C (initial C) a b 1)
    unfold shifted
    ring
  rw [hh,scores_formula,map_add,add_sub_cancel_right]

#print axioms design_gauge
#print axioms Balance.design_control
end
end MAIS.CosetSelection
