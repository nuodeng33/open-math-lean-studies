import O92Death
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-! # MAIS-O92: probability lower bound, for every Gaussian scale
The event is witnessed by a measurable cylinder of the stated exact mass.
Even without assuming a measurable trajectory selector we obtain that
measurable witness. For Borel outcome events the quotient is the usual
conditional probability. -/

open ProbabilityTheory MeasureTheory Set
open scoped ENNReal NNReal

namespace O92.Death
noncomputable section

abbrev Sample (G : Type*) := Fin 3 × G → ℝ
def gauss (τ : ℝ) := gaussianReal 0 ⟨τ^2,sq_nonneg _⟩
instance (τ : ℝ) : IsProbabilityMeasure (gauss τ) := by unfold gauss;infer_instance
def law (G : Type*) [Fintype G] (τ : ℝ) := Measure.pi fun _ : Fin 3 × G => gauss τ
instance (G : Type*) [Fintype G] (τ : ℝ) : IsProbabilityMeasure (law G τ) := by
  unfold law gauss
  infer_instance

def A : Set ℝ := Ioo (1/4) (1/2)
def B : Set ℝ := Ioo (-2) (-1)
def D : Set ℝ := Ioo (-3) (-2)
def E : Set ℝ := Ioo 0 (1/4)
def lower (p : ℕ) (τ : ℝ) :=
  (gauss τ A)^2 * (gauss τ B)^(2*(p-1)) * (gauss τ D) * (gauss τ E)^(p-1)

theorem lower_pos (p : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < lower p τ := by
  have hi : (⟨τ^2,sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have he : τ^2 = 0 := congrArg (fun t : ℝ≥0 => (t:ℝ)) h
    nlinarith
  have hpos (a b : ℝ) (h : a < b) : 0 < gauss τ (Ioo a b) := by
    apply pos_of_ne_zero
    intro hz
    have hv : volume (Ioo a b) = 0 := gaussianReal_absolutelyContinuous' 0 hi hz
    rw [Real.volume_Ioo] at hv
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' hv
  have ha : 0 < gauss τ A := hpos _ _ (by norm_num)
  have hb : 0 < gauss τ B := hpos _ _ (by norm_num)
  have hd : 0 < gauss τ D := hpos _ _ (by norm_num)
  have he : 0 < gauss τ E := hpos _ _ (by norm_num)
  simp only [lower,ENNReal.mul_pos_iff]
  exact ⟨⟨⟨ENNReal.pow_pos ha _,ENNReal.pow_pos hb _⟩,hd⟩,ENNReal.pow_pos he _⟩

variable {G : Type*} [Fintype G] [AddGroup G]
def init (x : Sample G) : Param G := WithLp.toLp 2 x
def activity (G : Type*) [Fintype G] [AddGroup G] : Set (Sample G) := {x | start (init x)}

theorem activity_measurable (G : Type*) [Fintype G] [AddGroup G] :
    MeasurableSet (activity G) := by
  have h : activity G = ⋃ a : G, ⋃ b : G,
      {x : Sample G | 0 < x (0,a) + x (1,b)} := by
    ext x
    simp only [activity,start,init,inp,ContinuousLinearMap.add_apply,co_apply,
      mem_setOf_eq,mem_iUnion]
    rfl
  rw [h]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    measurableSet_lt measurable_const (by fun_prop)

section
variable [DecidableEq G]

def boundSet (i : Fin 3 × G) :=
  if i.1 = 2 then (if i.2 = 0 then D else E) else (if i.2 = 0 then A else B)
def box (G : Type*) [AddGroup G] [DecidableEq G] : Set (Sample G) := univ.pi boundSet

omit [Fintype G] in
private theorem intervals (i : Fin 3 × G) : MeasurableSet (boundSet i) := by
  unfold boundSet
  split_ifs <;> exact measurableSet_Ioo

theorem box_measurable (G : Type*) [Fintype G] [AddGroup G] [DecidableEq G] :
    MeasurableSet (box G) :=
  MeasurableSet.pi countable_univ fun i _ => intervals i

theorem box_mass (G : Type*) [Fintype G] [AddGroup G] [DecidableEq G] (τ : ℝ) :
    law G τ (box G) = lower (Fintype.card G) τ := by
  have eq (U V : Set ℝ) :
      (∏ a : G, gauss τ (if a = 0 then U else V)) =
       gauss τ U * (gauss τ V)^(Fintype.card G-1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0:G)), if_pos rfl]
    congr 1
    calc
      _ = ∏ _a ∈ Finset.univ.erase (0:G), gauss τ V := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [if_neg (Finset.mem_erase.mp hj).1]
      _ = _ := by rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  rw [law,box,Measure.pi_pi,Fintype.prod_prod_type,Fin.prod_univ_three]
  simp only [boundSet,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,
    if_false,if_true,eq, lower, mul_comm 2 (Fintype.card G-1),pow_mul]
  ring

theorem box_good {x : Sample G} (hx : x ∈ box G) : Good (init x) := by
  have h0 : x (0,0) ∈ Ioo (1/4) (1/2) := by
    simpa [boundSet,A] using hx (0,0) (mem_univ _)
  have h1 : x (1,0) ∈ Ioo (1/4) (1/2) := by
    simpa [boundSet,A] using hx (1,0) (mem_univ _)
  have h2 : x (2,0) ∈ Ioo (-3) (-2) := by
    simpa [boundSet,D] using hx (2,0) (mem_univ _)
  have ha (a : G) (h : a ≠ 0) : x (0,a) ∈ Ioo (-2) (-1) := by
    simpa [boundSet,B,h] using hx (0,a) (mem_univ _)
  have hb (b : G) (h : b ≠ 0) : x (1,b) ∈ Ioo (-2) (-1) := by
    simpa [boundSet,B,h] using hx (1,b) (mem_univ _)
  have hg (j : G) (hj : j ≠ 0) : 2 < g j (init x) := by
    have hw : x (2,j) ∈ Ioo 0 (1/4) := by simpa [boundSet,E,hj] using hx (2,j) (mem_univ _)
    change 2 < x (2,j) - x (2,0)
    linarith [h2.2,hw.1]
  have hs : s (init x) = x (0,0) + x (1,0) := rfl
  refine ⟨⟨?_, fun j hj => by linarith [hg j hj]⟩,by linarith [h0.1,h1.1],
    by linarith [h0.2,h1.2],hg⟩
  intro a b h
  change x (0,a) + x (1,b) < 0
  by_cases h' : a = 0
  · subst a
    have hb' : b ≠ 0 := fun e => h (by rw [e])
    linarith [h0.2,(hb b hb').2]
  by_cases h'' : b = 0
  · subst b
    linarith [h1.2,(ha a h').2]
  linarith [(ha a h').2,(hb b h'').2]
end

variable [Nontrivial G]

/-- An explicit measurable subevent of initially active trajectories that die
by the square of the group order. No measurability of a selection is assumed. -/
theorem witness {τ : ℝ} (hτ : 0 < τ) (γ : Sample G → ℝ → Param G)
    (hγ : ∀ x ∈ activity G, γ x 0 = init x ∧ Flow full (γ x)) :
    ∃ U : Set (Sample G), MeasurableSet U ∧ U ⊆ activity G ∩ {x | Dies (γ x)} ∧
      0 < lower (Fintype.card G) τ ∧ law G τ U = lower (Fintype.card G) τ := by
  classical
  refine ⟨box G,box_measurable G,?_,lower_pos _ hτ,box_mass G τ⟩
  intro x hx
  have hi := box_good hx
  have h : x ∈ activity G := ⟨0,0,hi.2.1⟩
  exact ⟨h,finite_death (hγ x h).2 (by rwa [(hγ x h).1])⟩

theorem conditional {τ : ℝ} (hτ : 0 < τ) (γ : Sample G → ℝ → Param G)
    (hγ : ∀ x ∈ activity G, γ x 0 = init x ∧ Flow full (γ x)) :
    0 < law G τ (activity G) ∧
    0 < lower (Fintype.card G) τ ∧
    lower (Fintype.card G) τ ≤
      law G τ (activity G ∩ {x | Dies (γ x)}) / law G τ (activity G) := by
  obtain ⟨U,_,hU,hp,he⟩ := witness hτ γ hγ
  have h : lower (Fintype.card G) τ ≤ law G τ (activity G ∩ {x | Dies (γ x)}) :=
    he.ge.trans (measure_mono hU)
  exact ⟨hp.trans_le (h.trans (measure_mono inter_subset_left)),hp,
    h.trans ((div_one _).symm.trans_le (ENNReal.div_le_div_left prob_le_one _))⟩
end
end O92.Death
#print axioms O92.Death.witness
#print axioms O92.Death.conditional
