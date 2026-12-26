import RankCompetition.TR05.Escape

/-! Label the two divergent summands by opposite ends of the compactified
line. Distinct finite amplitudes keep the other ordered rows apart. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
variable {p : Entry n} {a b : Fin r}

def clip (u : ℝ) := u / (1+|u|)

def label (a b : Fin r) (x : Space p r) (k : Fin r) :=
  let t := x (time p a)
  let u := x (time p k)
  if k=a then 1 / (t+1)
  else if k=b then (t*u-1) / (t + |t*u-1|)
  else clip u

def Tagged (a b : Fin r) (x : Space p r) :=
  Function.Injective (label a b x) ∧ ∀ k, label a b x k ≠ 0

theorem clip_scaled {t : ℝ} (ht : 0 < t) (s : ℝ) :
    clip s = (t*s)/(t+|t*s|) := by
  unfold clip
  rw [abs_mul,abs_of_pos ht,show t+t*|s|=t*(1+|s|) by ring]
  exact (mul_div_mul_left _ _ ht.ne').symm

theorem label_eq {x : Space p r} (ht : 0 < x (time p a)) (b k : Fin r) :
    label a b x k = clip (twist a b x (time p k)) := by
  by_cases ha : k=a
  · subst k
    rw [time_twist,clip_scaled ht, mul_inv_cancel₀ ht.ne',abs_one]
    simp [label]
  by_cases hb : k=b
  · have h : twist a b x (time p k) = x (time p k) - (x (time p a))⁻¹ := by
      simp [twist,time,hb,show b ≠ a from hb ▸ ha]
    rw [h,clip_scaled ht,mul_sub,mul_inv_cancel₀ ht.ne']
    simp [label,hb,show b ≠ a from hb ▸ ha]
  · simp [label,ha,hb,twist,time]

theorem continuous_label {x : Space p r} (ht : x (time p a) = 0) (b k : Fin r) :
    ContinuousAt (fun y => label a b y k) x := by
  have ha : ContinuousAt (fun y : Space p r => y (time p a)) x :=
    (PiLp.continuous_apply 2 (fun _ : Key p r => ℝ) (time p a)).continuousAt
  have hk : ContinuousAt (fun y : Space p r => y (time p k)) x :=
    (PiLp.continuous_apply 2 (fun _ : Key p r => ℝ) (time p k)).continuousAt
  have h1 : ContinuousAt (fun _ : Space p r => (1:ℝ)) x := continuousAt_const
  unfold label clip
  dsimp only
  split_ifs
  · exact h1.div (ha.add h1) (show x (time p a) + 1 ≠ 0 by rw [ht]; norm_num)
  · have h := (ha.mul hk).sub h1
    exact h.div (ha.add h.abs) (show x (time p a)+|x (time p a)*x (time p k)-1| ≠ 0 by rw [ht];norm_num)
  · exact hk.div (h1.add hk.abs) (show 1+|x (time p k)| ≠ 0 by positivity)

theorem keep_labels {X : Type*} [TopologicalSpace X]
    (L : X → Fin r → ℝ) (x : X) (hc : ∀ i, ContinuousAt (fun y => L y i) x)
    (h : Function.Injective (L x) ∧ ∀ i, L x i ≠ 0) :
    ∃ V ∈ 𝓝 x, (∀ y ∈ V, ∀ i, L y i ≠ 0) ∧
      ∀ y ∈ V, ∀ z ∈ V, ∀ i k, L y i = L z k → i=k := by
  have hne : ∀ᶠ y in 𝓝 x, ∀ i, L y i ≠ 0 :=
    eventually_all.mpr fun i => (hc i).eventually_ne (h.2 i)
  have hp : ∀ᶠ w : X × X in 𝓝 (x,x), ∀ i k,
      L w.1 i = L w.2 k → i=k := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro k
    by_cases he : i=k
    · exact Eventually.of_forall fun _ _ => he
    have hl : ContinuousAt (fun w : X × X => L w.1 i) (x,x) :=
      (hc i).comp (x:=(x,x)) (f:=Prod.fst) continuous_fst.continuousAt
    have hr : ContinuousAt (fun w : X × X => L w.2 k) (x,x) :=
      (hc k).comp (x:=(x,x)) (f:=Prod.snd) continuous_snd.continuousAt
    have hh : L x i - L x k ≠ 0 := sub_ne_zero.mpr (fun e => he (h.1 e))
    filter_upwards [(hl.sub hr).eventually_ne hh] with w hw
    exact fun e => (hw (sub_eq_zero.mpr e)).elim
  obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp hp
  refine ⟨u ∩ v ∩ {y | ∀ i, L y i ≠ 0},inter_mem (inter_mem hu hv) hne,?_,?_⟩
  · exact fun _ hy => hy.2
  · exact fun y hy z hz => @hs (y,z) ⟨hy.1.1,hz.1.2⟩

theorem label_separation {x : Space p r} (ht : x (time p a) = 0) (h : Tagged a b x) :
    ∃ V ∈ 𝓝 x,
      (∀ y ∈ V, 0 < y (time p a) → ∀ i, twist a b y (time p i) ≠ 0) ∧
      (∀ y ∈ V, ∀ z ∈ V, 0 < y (time p a) → 0 < z (time p a) → ∀ i k,
        term a b i y = term a b k z → i=k) := by
  obtain ⟨V,hV,hne,hs⟩ := keep_labels (label a b) x (continuous_label ht b) h
  refine ⟨V,hV,?_,?_⟩
  · intro y hy ty i hi
    apply hne y hy i
    rw [label_eq ty,hi]
    simp [clip]
  · intro y hy z hz ty tz i k heq
    apply hs y hy z hz i k
    rw [label_eq ty,label_eq tz,←term_pivot,←term_pivot,heq]

theorem recover (hab : a ≠ b) {y z : Space p r}
    (hy : y (time p a) ≠ 0) (hz : z (time p a) ≠ 0)
    (hy' : ∀ k, twist a b y (time p k) ≠ 0) (hz' : ∀ k, twist a b z (time p k) ≠ 0)
    (he : ∀ k, term a b k y = term a b k z) : y=z := by
  have hp (k) : data a b k y = data a b k z := by
    have ht := congrArg (NLA.TR06.tensorToPivotData p) (he k)
    change NLA.TR06.tensorToPivotData p (NLA.TR06.tensorFromPivotData p (data a b k y)) =
      NLA.TR06.tensorToPivotData p (NLA.TR06.tensorFromPivotData p (data a b k z)) at ht
    rw [NLA.TR06.tensorToPivotData_from _ _ (hy' k),NLA.TR06.tensorToPivotData_from _ _ (hz' k)] at ht
    exact ht
  have hq : twist a b y = twist a b z := by
    ext ⟨k,l⟩
    cases l with
    | none => exact congrArg Prod.fst (hp k)
    | some j => exact congrFun (congrArg Prod.snd (hp k)) j
  exact (back_twist hab hy).symm.trans
    ((congrArg (back a b) hq).trans (back_twist hab hz))

/-- Full rank of the pair chart with its scalar time coordinate retained. -/
def Transverse (a b : Fin r) (x : Space p r) : Prop :=
  Function.Injective (NLA.TR06.pairedL2Map (fderiv ℝ (total a b) x) (axis (time p a)))

end Pair
end RankCompetition.TR05
