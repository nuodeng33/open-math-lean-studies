module

public import PairBBound.Displacement

@[expose] public section

/-! Chapter 4 §4.6. Uniform projection of the regular finite part of the
projective circle. Only genuine recovered coordinates are modified. -/
namespace MultiplicationBudget.BUniform
open Set Metric PairB PairBBound
noncomputable section

def Repair (z : Data) (δ C : ℝ) : Prop := ∃ w, criterion w ∧ dist w z ≤ C*δ

theorem Repair.mono {z : Data} {δ C C' : ℝ} (h : Repair z δ C) (hd : 0 ≤ δ)
    (hc : C ≤ C') : Repair z δ C' := by
  obtain ⟨w,hw,hc'⟩ := h
  exact ⟨w,hw,hc'.trans (mul_le_mul_of_nonneg_right hc hd)⟩

theorem coord_norm (v : Column) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  rw [←Real.norm_eq_abs]
  exact norm_le_pi_norm v i

theorem clear_first {z : Data} {p q : ℝ} (hp : (p,q) ∈ circle) (h : cond z p q) :
    ∃ w, criterion w ∧ dist w z ≤ ‖x z‖ := by
  let R := x z 2
  let w : Data :=
    (![z.1 0,z.1 1,z.1 2,z.1 3,z.1 4+p*q*R,-z.2.1 0,-z.2.1 1,z.1 7-q*q*R],
     ![z.2.1 0,z.2.1 1,z.2.1 2-p*p*R,z.2.1 3+p*q*R],z.2.2)
  have hx : x w = 0 := by
    funext i
    fin_cases i <;> simp [x,w,R]
    change p^2+q^2=1 at hp
    linear_combination -(z.2.1 2+z.1 7)*hp
  have hc : criterion w := by
    rw [circle_iff]
    refine ⟨(p,q),hp,?_,?_,?_⟩
    · change q*(z.2.1 2-p*p*R)+p*(z.1 4+p*q*R)=0
      linear_combination h.1
    · change q*(z.2.1 3+p*q*R)+p*(z.1 7-q*q*R)=0
      linear_combination h.2
    intro i j
    rw [hx];simp
  obtain ⟨hp',hq'⟩ := circle_bounds hp
  have hm (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      |a| * |b| * |R| ≤ ‖x z‖ :=
    (mul_le_of_le_one_left (abs_nonneg R)
      ((mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _))).trans
        (coord_norm (x z) 2)
  have hc0 : |-z.2.1 0-z.1 5| ≤ ‖x z‖ := by
    rw [show -z.2.1 0-z.1 5 = -(x z 0) by simp [x];ring,abs_neg]
    exact coord_norm _ _
  have hc1 : |-z.2.1 1-z.1 6| ≤ ‖x z‖ := by
    rw [show -z.2.1 1-z.1 6 = -(x z 1) by simp [x];ring,abs_neg]
    exact coord_norm _ _
  refine ⟨w,hc,controls (norm_nonneg _) ?_ ?_ ?_⟩
  · intro i
    fin_cases i <;> simp [w,hc0,hc1,hm p q hp' hq']
    simpa using hm q q hq' hq'
  · intro i
    fin_cases i <;> simp [w,hm p q hp' hq']
    simpa using hm p p hp' hp'
  intro i; simp [w]

theorem pivot_multiplier {v w : Column} {δ : ℝ} (hd : 0 < δ) (hv : δ ≤ ‖v‖)
    (h : wedge v w ≤ δ^2) : ∃ b : ℝ, ∀ j, |w j-b*v j| ≤ δ := by
  obtain ⟨i,hi⟩ := PairBBound.attained v
  have hpos := hd.trans_le hv
  have hn : v i ≠ 0 := abs_pos.mp (hi.symm ▸ hpos)
  refine ⟨w i/v i,?_⟩
  intro j
  apply le_of_mul_le_mul_left _ hpos
  have hj : ‖v‖ * |w j-w i/v i*v j| ≤ wedge v w := by
    rw [←hi,←abs_mul,show v i*(w j-w i/v i*v j)=minor v w i j by unfold minor;field_simp]
    exact minor_bound .. 
  exact (hj.trans h).trans (by rw [sq];exact mul_le_mul_of_nonneg_right hv hd.le)

theorem adjust_near {z : Data} {b k R : ℝ} (h : linear z b) (hr : 0 ≤ R)
    (he : ∀ j, |y z b j-k*x z j| ≤ R) :
    ∃ w, criterion w ∧ dist w z ≤ R := by
  let w := adjust z b (k • x z)
  have hw : criterion w := by
    refine Or.inl ⟨b,adjusted_linear ..,?_⟩
    rw [show w = adjust z b (k • x z) from rfl,adjusted_x,adjusted_y,h.base]
    exact parallel.scale (x z) k 
  refine ⟨w,hw,controls hr ?_ ?_ ?_⟩
  · intro i; simp [w,adjust,hr]
  · intro i; fin_cases i <;> simp [w,adjust,h.1,h.2,hr]
  intro i
  fin_cases i <;> simp [w,adjust,hr]
  · rw [abs_sub_comm]; exact he _
  · rw [abs_sub_comm]; exact he _
  rw [abs_sub_comm]; exact he _

theorem finite_projection {z : Data} {p q δ a : ℝ}
    (hp : (p,q) ∈ circle) (h : cond z p q) (hd : 0 < δ)
    (hw : rankError z p q ≤ δ^2) (ha : 0 < a) (hq : a ≤ |q|) :
    Repair z δ (max 1 (a^3)⁻¹) := by
  by_cases hv : ‖x z‖ ≤ δ
  · obtain ⟨w,hw',hh⟩ := clear_first hp h
    exact ⟨w,hw',(hh.trans hv).trans (le_mul_of_one_le_left hd.le (le_max_left ..))⟩
  have hn : q ≠ 0 := abs_pos.mp (ha.trans_le hq)
  let b := p/q
  have hb : b*q = p := div_mul_cancel₀ p hn
  have hl : linear z b := by
    constructor
    · apply mul_right_cancel₀ hn
      rw [mul_assoc,hb]
      linarith only [h.1]
    apply mul_right_cancel₀ hn
    rw [mul_assoc,hb]
    linarith only [h.2]
  obtain ⟨k,hk⟩ := pivot_multiplier (v:=x z) (w:=hom z p q) hd (le_of_not_ge hv) hw
  have hy : hom z p q = (-q^3) • y z b := by
    conv_lhs => rw [←hb]
    exact hom_chart .. 
  have hnear (j : Fin 3) : |y z b j-k/(-q^3)*x z j| ≤ (a^3)⁻¹*δ := by
    apply (le_inv_mul_iff₀ (by positivity : 0 < a^3)).mpr
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hq 3) (abs_nonneg _)).trans ?_
    rw [←abs_pow,←abs_neg (q^3),←abs_mul]
    have hj := hk j
    rw [hy,Pi.smul_apply,smul_eq_mul] at hj
    rw [mul_sub,←mul_assoc,mul_div_cancel₀ _ (neg_ne_zero.mpr (pow_ne_zero 3 hn))]
    exact hj
  obtain ⟨w,hw',hh⟩ := adjust_near hl (by positivity) hnear
  exact ⟨w,hw',hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hd.le)⟩

#print axioms Repair
#print axioms Repair.mono
#print axioms coord_norm
#print axioms clear_first
#print axioms pivot_multiplier
#print axioms adjust_near
#print axioms finite_projection
end
end MultiplicationBudget.BUniform
