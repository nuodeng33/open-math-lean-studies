module

public import StructureCompetition.BinaryForms.GridLabels

/-! The two-axis orbits merge in odd degree and split by relative sign in even degree. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {s t a b : ℝ} {d : ℕ}

theorem axis_right_angle (ho : cos (s-t)=0) : |sin (t-s)|=1 := by
  have hh := cos_sq_add_sin_sq (t-s)
  rw [cosine_rev t s,ho] at hh
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  linarith only [hh]

theorem signed_cos (x : ℝ) (ha : |a|=1) : cos (a*x)=cos x := by
  rcases eq_or_eq_neg_of_abs_eq ha with rfl|rfl
  · rw [one_mul]
  rw [neg_one_mul,cos_neg]

theorem signed_sin (x : ℝ) (ha : |a|=1) : sin (a*x)=a*sin x := by
  rcases eq_or_eq_neg_of_abs_eq ha with rfl|rfl
  · rw [one_mul,one_mul]
  rw [neg_one_mul,sin_neg,neg_one_mul]

theorem signed_even (ha : |a|=1) (he : Even d) : a^d=1 := by
  rcases eq_or_eq_neg_of_abs_eq ha with rfl|rfl
  · rw [one_pow]
  exact he.neg_one_pow

theorem signed_odd (ha : |a|=1) (he : Odd d) : a^d=a := by
  rcases eq_or_eq_neg_of_abs_eq ha with rfl|rfl
  · rw [one_pow]
  exact he.neg_one_pow

theorem relative_axis (ho : cos (s-t)=0) (x : ℝ) : cos (x-t)=sin (x-s)*sin (t-s) := by
  conv_lhs => rw [show x-t=x-s-(t-s) by ring,cos_sub,cosine_rev t s,ho,mul_zero,zero_add]

theorem axes_action (ho : cos (s-t)=0) (ha : |a|=1) {e : ℝ} (he : |e|=1)
    {z : Bool} (hb : b*sin (t-s)^d=a*orientation z*e^d) :
    Related (traceForm d (twoAxes d s t a b)) (reference d 2 z) := by
  refine ⟨a,-(e*s),e,abs_ne_zero.mp (ha.trans_ne one_ne_zero),he,fun x => ?_⟩
  simp only [axes_trace,relative_axis ho x,reference,OfNat.ofNat_ne_zero,ite_false,
    show (2:ℕ)≠1 by decide,ite_true,←sub_eq_add_neg,←mul_sub,signed_cos _ he,signed_sin _ he,
    mul_pow]
  linarith only [congrArg (fun r => r*sin (x-s)^d) hb]

theorem axes_rep (hg : 3≤d) (hs : s∈period) (ht : t∈period)
    (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) :
    ∃ z : Bool, (z=true ↔ Even d ∧ a=b) ∧ Represents d (twoAxes d s t a b) 2 z := by
  have h := axes_support (by omega : 2≤d) hs ht ho ha hb
  have hn : s≠t := fun e => by rw [e,sub_self,cos_zero] at ho;exact one_ne_zero ho
  have hc : (contacts d (twoAxes d s t a b)).ncard=2 := by
    rw [h.double_all hn hg,Set.ncard_pair hn]
  have hr := axis_right_angle ho
  by_cases he : Even d
  · by_cases eq : a=b
    · subst b
      refine ⟨true,⟨fun _ => ⟨he,rfl⟩,fun _ => rfl⟩,label_eq.mpr ⟨hc,fun _ => rfl,
        fun _ => ⟨he,?_⟩⟩,axes_action ho ha abs_one ?_⟩
      · have nn (x : ℝ) : 0≤cos (x-s)^d+cos (x-t)^d :=
          add_nonneg (he.pow_nonneg _) (he.pow_nonneg _)
        intro x y
        rw [axes_trace,axes_trace,←mul_add,←mul_add,mul_mul_mul_comm,←sq,signed_square ha,one_mul]
        exact mul_nonneg (nn x) (nn y)
      rw [signed_even hr he,one_pow]
      simp [orientation]
    have hh : a*b= -1 := by
      rcases eq_or_eq_neg_of_abs_eq ha with rfl|rfl <;>
        rcases eq_or_eq_neg_of_abs_eq hb with rfl|rfl <;> norm_num at *
    refine ⟨false,⟨fun hv => (Bool.false_ne_true hv).elim,fun hv => (eq hv.2).elim⟩,
      label_eq.mpr ⟨hc,?_,fun hv => (Bool.false_ne_true hv).elim⟩,axes_action ho ha abs_one ?_⟩
    · intro hv
      have hz := hv.2 s t
      obtain ⟨h₁,h₂⟩ := axes_values (by omega : 0<d) ho a b
      rw [h₁,h₂,hh] at hz
      norm_num at hz
    rw [signed_even hr he,one_pow]
    change b*1=a*(-1)*1
    linarith only [congrArg (fun z : ℝ => a*z) hh,
      congrArg (fun z : ℝ => b*z) (signed_square ha)]
  have odd := (Nat.even_or_odd d).resolve_left he
  let e := -a*b*sin (t-s)
  have hu : |e|=1 := by unfold e;rw [abs_mul,abs_mul,abs_neg,ha,hb,hr,one_mul,one_mul]
  refine ⟨false,⟨fun hv => (Bool.false_ne_true hv).elim,fun hv => (he hv.1).elim⟩,
    label_eq.mpr ⟨hc,fun hv => (he hv.1).elim,fun hv => (Bool.false_ne_true hv).elim⟩,
    axes_action ho ha hu ?_⟩
  rw [signed_odd hu odd,signed_odd hr odd]
  change b*sin (t-s)=a*(-1)*(-a*b*sin (t-s))
  linarith only [congrArg (fun z : ℝ => z*b*sin (t-s)) (signed_square ha)]

end
end StructureCompetition.BinaryForms
