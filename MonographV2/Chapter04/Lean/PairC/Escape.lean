module

public import PairC.EscapeBound
public import PairC.EscapeRows
public import PairC.FiniteCross

/-! PAIR-CHARTS. Only the singular limit is possible when the cross parameter goes to infinity. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

variable {p : Base} {K N : Six} {x : Four} {a : Aux} {j b r s t : ℝ} {y : Data}

variable {Y : ℕ → Data} {X : ℕ → Four} {B : ℕ → ℝ}

lemma self_zero (hy : Tendsto Y atTop (𝓝 y)) (hb : Escapes B)
    {f g : Data → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i, g (Y i) = -f (Y i)*B i) : f y = 0 := by
  have ht := (hg.continuousAt.tendsto.comp hy).neg.mul hb.1
  rw [mul_zero] at ht
  refine tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.tendsto.comp hy) ht ?_
  filter_upwards [hb.2] with i hi
  simp only [Function.comp_apply,h,neg_mul,neg_neg]
  field_simp

set_option maxHeartbeats 650000 in
theorem infinite_cross (hy : Tendsto Y atTop (𝓝 y)) (hb : Escapes B)
    (h : ∀ i, Cross (Y i) (B i) ∧
      q (Y i).1 (X i) = trial (Y i).1 (Y i).2.1 (Y i).2.2 (B i)) : atInfinity y := by
  refine ⟨self_zero hy hb (f := fun u => u.1 4) (g := fun u => u.2.1 3)
      (by fun_prop) (by fun_prop) (fun i => (h i).1.1),
    self_zero hy hb (f := fun u => u.1 7) (g := fun u => u.2.1 4)
      (by fun_prop) (by fun_prop) (fun i => (h i).1.2),?_⟩
  let t := fun i => (B i)⁻¹
  have hs : ∀ᶠ i in atTop, Scaled (Y i) (X i) (t i) :=
    hb.2.mono (fun i hi => scaled_rows (h i).2 hi)
  have ht : Tendsto t atTop (𝓝 0) := hb.1
  have ct (f : Data → ℝ → ℝ) (hc : Continuous (fun z : Data × ℝ => f z.1 z.2)) :
      Tendsto (fun i => f (Y i) (t i)) atTop (𝓝 (f y 0)) :=
    hc.continuousAt.tendsto.comp (hy.prodMk_nhds ht)
  have wp (k : Fin 8) : Tendsto (fun i => (Y i).1 k) atTop (𝓝 (y.1 k)) :=
    (continuous_apply k).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hy)
  have hd := ct leading (by unfold leading;fun_prop)
  rw [show leading y 0 = 4 by simp [leading]] at hd
  have ha := hs.mono (fun _ hi => hi.head)
  obtain ⟨hx,hu⟩ := shrink_pair ht hd (ct middle₁ (by unfold middle₁;fun_prop)) ha
    (hs.mono (fun _ hi => hi.m₁))
  have hv := (shrink_pair ht hd (ct middle₂ (by unfold middle₂;fun_prop)) ha
    (hs.mono (fun _ hi => hi.m₂))).2
  have u := hu.add (hx.mul (wp 5))
  have v := hv.add (hx.mul (wp 6))
  have r := ht.mul (ct last₁ (by unfold last₁;fun_prop))
  have s := ht.mul (ct last₂ (by unfold last₂ ρ;fun_prop))
  rw [zero_mul,add_zero] at u v
  rw [zero_mul] at r s
  exact ⟨squeeze_escape (y := fun i => X i 1*t i) (wp 2) u r (hs.mono (fun _ hi => hi.l₁)),
    squeeze_escape (y := fun i => X i 1*t i) (wp 3) v s (hs.mono (fun _ hi => hi.l₂))⟩

theorem raw_necessary (h : y ∈ closure raw) : criterion y := by
  obtain ⟨p,hm,hp⟩ := mem_closure_iff_seq_limit.mp h
  change ∀ n, ∃ b, Cross (p n) b ∧ ∃ x, q (p n).1 x = trial (p n).1 (p n).2.1 (p n).2.2 b at hm
  choose B hB using hm
  rcases finite_or_escape B with ⟨b,k,hk,hb⟩|he
  · exact .inl ⟨b,finite_cross (hp.comp hk.tendsto_atTop) hb (fun i => hB (k i))⟩
  choose X hx using fun i => (hB i).2
  exact .inr (infinite_cross hp he (X := X) (fun i => ⟨(hB i).1,hx i⟩))

end
end MultiplicationBudget.PairC
