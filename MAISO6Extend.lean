module

public import MAISO6Slide

@[expose] public section

/-! Extending one block by a fresh hidden row preserves integrability
of its negative determinant power times any unchanged measurable weight. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal
variable {p n : ℕ} {J : Type} {α δ : ℝ}

def keyed (r : Fin n → J) (w : Params J p) : Rows n p := features w ∘ r
def weight (α : ℝ) (r : Fin n → J) (c : Cols n p) (w : Params J p) :=
  invpow α (minor (keyed r w) c)
def addRow [DecidableEq J] (j : J) (t : InputPair p) : Params J p :=
  fun i => if i = j then (t.1,t.2,0) else 0

theorem keyed_cont (r : Fin n → J) : Continuous (keyed (p:=p) r) := by
  unfold keyed features inputs square pre
  simp only [Function.comp_def]
  fun_prop

theorem weight_meas [Fintype J] (α : ℝ) (r : Fin n → J) (c : Cols n p) :
    Measurable (weight α r c) :=
  ((invpow_cont α).comp ((minor_cont c).comp (keyed_cont r))).measurable

variable [DecidableEq J]

theorem addRow_cont (j : J) : Continuous (addRow (p:=p) j) := by
  apply continuous_pi
  intro i
  by_cases hi : i = j <;> simp only [addRow,hi,if_true,if_false] <;> fun_prop

theorem addRow_zero (j : J) : addRow (p:=p) j 0 = 0 := by
  ext i <;> by_cases hi : i = j <;> simp [addRow,hi]

theorem keyed_invariant {r : Fin n → J} {j : J} (h : j ∉ range r)
    (w : Params J p) (t : InputPair p) : keyed r (w+addRow j t) = keyed r w := by
  funext i
  have hi : r i ≠ j := fun he => h ⟨i,he⟩
  simp [keyed,features,inputs,addRow,hi]

theorem keyed_add {r : Fin n → J} {j : J} (h : j ∉ range r)
    (w : Params J p) (t : InputPair p) :
    keyed (Fin.cons j r) (w+addRow j t) =
    Fin.cons (square (inputs w j + t)) (keyed r w) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [keyed,features,inputs,addRow];rfl
  | succ i =>
    rw [Fin.cons_succ]
    have he := congrFun (keyed_invariant h w t) i
    simpa only [keyed,Function.comp_apply,Fin.cons_succ] using he

theorem input_haar : (volume : Measure (InputPair p)).IsAddHaarMeasure := by
  letI : (volume : Measure (Lookup p)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  change Measure.IsAddHaarMeasure ((volume : Measure (Lookup p)).prod (volume : Measure (Lookup p)))
  exact Measure.prod.instIsAddHaarMeasure _ _

variable [Fintype J] (μ : Measure (Params J p)) [μ.IsAddHaarMeasure]

theorem extend_weight (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ)
    {r : Fin n → J} {c : Cols n p} {a : Cell p} {j : J}
    (hj : j ∉ range r) (hc : a ∉ range c) {x : Params J p}
    (hz : ∀ᶠ w in 𝓝 x, Separated δ (keyed r w)) {g : Params J p → ℝ≥0∞}
    (hg : Measurable g) (hi : ∀ w t, g (w+addRow j t) = g w)
    (hm : LocalMoment μ x (fun w => weight α r c w * g w)) :
    LocalMoment μ x (fun w => weight α (Fin.cons j r) (Fin.cons a c) w * g w) := by
  let ν := (volume : Measure (InputPair p))
  letI : ν.IsAddHaarMeasure := input_haar
  obtain ⟨R,hR,hf,hs⟩ := LocalMoment.within μ hm hz
  obtain ⟨ρ,hρ,K,hk,hb⟩ := sliding μ ν (x:=x) hR (addRow_cont j) (addRow_zero j)
  have hle := hb _ ((weight_meas α (Fin.cons j r) (Fin.cons a c)).mul hg)
  have hcost := rowCost_finite ν ha' hd ρ
  refine ⟨R/2,half_pos hR,ne_top_of_le_ne_top (ENNReal.mul_ne_top hk
    (ENNReal.mul_ne_top hcost hf)) (hle.trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← lintegral_const_mul' _ _ hcost]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  simp only [Pi.mul_apply]
  simp_rw [hi w]
  have ht : Measurable (fun t : InputPair p => weight α (Fin.cons j r) (Fin.cons a c) (w + addRow j t)) := ((weight_meas α (Fin.cons j r) (Fin.cons a c)).comp
    (continuous_const.add (addRow_cont j) : Continuous (fun t : InputPair p => w + addRow j t)).measurable)
  rw [lintegral_mul_const _ ht,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  simp_rw [weight,keyed_add hj]
  exact minor_moment ν ha ha' hd (keyed r w) c hc (hs w hw) ρ (inputs w j)

#print axioms extend_weight
end
end MAIS.O6
