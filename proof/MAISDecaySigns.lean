module

public import MAISDecayAdjoint

@[expose] public section

/-! Use zero-slope mixed gates only for an algebraic subtraction,
not as a claim of simultaneous attainability in the Clarke hull. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Filter Topology Set
open scoped Classical

variable {J : Type} [Fintype J] {C : J → Cell} {r : ℝ}

namespace Cell
def fee (j : Cell) (u : ℝ) (a b : S5) :=
  if j.A a then (if j.B b then -u else j.q*u)
  else (if j.B b then j.q*u else 0)

variable {j : Cell} {u : ℝ}

theorem fee_left (hj : j.Regular) (h : j.q^2*u = 240*r*j.h) (a : S5) :
    (∑ b, j.fee u a b) = -(2*r*120^2)*j.u a := by
  by_cases ha : j.A a <;> simp only [fee,Cell.u,ha,if_true,if_false] <;>
    rw [freq_sum hj.cb] <;> linarith only [h]

theorem fee_right (hj : j.Regular) (h : j.q^2*u = 240*r*j.h) (b : S5) :
    (∑ a, j.fee u a b) = -(2*r*120^2)*j.v b := by
  by_cases hb : j.B b <;> simp only [fee,Cell.v,hb,if_true,if_false] <;>
    rw [freq_sum hj.ca] <;> linarith only [h]

theorem fee_cancel (hj : j.Regular) (h : j.q^2*u = 240*r*j.h) (x y : S5 → ℝ) :
    (∑ a, ∑ b, j.fee u a b * (x a + y b)) =
      -(2*r*120^2)*((∑ a, j.u a*x a)+(∑ b, j.v b*y b)) := by
  simp only [mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun a b => j.fee u a b * y b)]
  simp only [← Finset.sum_mul,fee_left hj h,fee_right hj h,mul_assoc,Finset.mul_sum]

end Cell

structure Signs (C : J → Cell) (r : ℝ) (b : J → ℝ) : Prop where
  pos : ∀ j, 0 < b j
  eqn : ∀ j, (C j).q^2*b j = 240*r*(C j).h
  hit : ∀ j x y, (C j).A x → (C j).B y → gateCost C j x y = -b j
  tie : ∀ j x y, (C j).u x + (C j).v y = 0 → (C j).q*b j < gateCost C j x y

variable {b : J → ℝ}

theorem Signs.deriv (hs : Signs C r b) (hb : Balance C r) (hc : ∀ j, (C j).Regular)
    {m : BitGate J S5} (hm : network C ∈ wallSet m) (v : Weights J S5) :
    fderiv ℝ (chartEnergy r m) (network C) v =
      (∑ j, ∑ a, ∑ d, (bits m j a d*gateCost C j a d - (C j).fee (b j) a d) *
        (v.1 j a+v.2.1 j d)) / 120^2 := by
  rw [hb.physical hc hm,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [Cell.fee_cancel (hc j) (hs.eqn j)]
  ring

theorem Signs.slack (hs : Signs C r b) (hc : ∀ j, (C j).Regular) :
    ∃ ε > 0, ∀ j x y, (C j).u x + (C j).v y = 0 →
      ε ≤ (C j).q*b j ∧ ε ≤ gateCost C j x y - (C j).q*b j := by
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j x y, (C j).u x + (C j).v y = 0 →
      ε ≤ (C j).q*b j ∧ ε ≤ gateCost C j x y - (C j).q*b j := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases h : (C j).u x + (C j).v y = 0
    · have hp := mul_pos (hc j).good.1 (hs.pos j)
      have hq := sub_pos.mpr (hs.tie j x y h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hq)] with ε h1 h2 _
      exact ⟨h1.le,h2.le⟩
    · exact Eventually.of_forall (fun _ h' => (h h').elim)
  exact ((eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioi 0).and hh).exists

theorem le_sum_norm {I E : Type} [Fintype I] [NormedAddCommGroup E] (f : I → E) :
    ‖f‖ ≤ ∑ i, ‖f i‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (f i))).mpr
    fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem Signs.sharp (hs : Signs C r b) (hb : Balance C r) (hc : ∀ j, (C j).Regular) :
    ∃ δ > 0, Sharp r δ (network C) := by
  obtain ⟨ε,hε,hmix⟩ := hs.slack hc
  refine ⟨ε/120^2,by positivity,fun m hm v hv => ?_⟩
  rw [hs.deriv hb hc hm,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (le_sum_norm _) hε.le).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  apply (mul_le_mul_of_nonneg_left (le_sum_norm _) hε.le).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  apply (mul_le_mul_of_nonneg_left (le_sum_norm _) hε.le).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hi := hm j x y
  have hr := (C j).hpos (hc j).good
  change ε*‖if (C j).u x + (C j).v y = 0 then v.1 j x + v.2.1 j y else (0:ℝ)‖ ≤ _
  by_cases he : (C j).u x + (C j).v y = 0
  · have hfee : (C j).fee (b j) x y = (C j).q*b j := by
      by_cases ha : (C j).A x <;> by_cases hd : (C j).B y <;>
        simp [Cell.fee,Cell.u,Cell.v,ha,hd] at he ⊢ <;> linarith
    obtain ⟨h1,h2⟩ := hmix j x y he
    have hdir := hv j x y he
    rw [if_pos he,hfee,Real.norm_eq_abs]
    by_cases hm' : m j x y
    · rw [if_pos hm'] at hdir
      rw [abs_of_nonneg hdir,bits,if_pos hm',one_mul]
      exact mul_le_mul_of_nonneg_right h2 hdir
    · rw [if_neg hm'] at hdir
      rw [abs_of_nonpos hdir,bits,if_neg hm',zero_mul, zero_sub,neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_right h1 (neg_nonneg.mpr hdir)
  · rw [if_neg he,norm_zero,mul_zero]
    have h0 : bits m j x y * gateCost C j x y = (C j).fee (b j) x y := by
      by_cases ha : (C j).A x
      · by_cases hd : (C j).B y
        · have hx : m j x y = true := by
            by_contra hn
            rw [if_neg hn] at hi
            exact not_lt_of_ge hi ((C j).active (hc j).good ha hd)
          rw [bits,if_pos hx,one_mul,hs.hit j x y ha hd,Cell.fee,if_pos ha,if_pos hd]
        · exact (he (by simp [Cell.u,Cell.v,ha,hd])).elim
      · by_cases hd : (C j).B y
        · exact (he (by simp [Cell.u,Cell.v,ha,hd])).elim
        · have hx : ¬m j x y = true := by
            intro hh
            simp [network,Cell.u,Cell.v,ha,hd,hh] at hi
            linarith
          rw [bits,if_neg hx,zero_mul,Cell.fee,if_neg ha,if_neg hd]
    rw [h0,sub_self,zero_mul]

#print axioms Signs.sharp
end
end MAIS.CosetSelection
