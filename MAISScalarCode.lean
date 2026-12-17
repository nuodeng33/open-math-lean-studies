module

public import MAISTiedBound

@[expose] public section

/-! Proposition 9: exact optimization over all nonnegative scalar codes, including
mixed signs, absent atoms, and arbitrary dictionary size. -/
open Set MeasureTheory
open scoped BigOperators Classical
namespace MAIS.AlignmentFrontier.Tied.Recovery
noncomputable section
variable {m d : ℕ} {D : Fin d → ℝ} {α h M : ℝ}

def sign (σ : Bool) : ℝ := if σ then 1 else -1
def legal (D : Fin d → ℝ) : Prop := ∀ i, |D i| ≤ 1
def signs (w : Fin m → ℝ) : Set Bool := {σ | ∃ i, 0 < sign σ * w i}
def peak (D : Fin d → ℝ) (σ : Bool) := sSup (insert 0 (range (fun i => sign σ * D i)))
def coeff (D z : Fin d → ℝ) := ∑ i, D i * z i
def penalty (D : Fin d → ℝ) (α h : ℝ) (z : Fin d → ℝ) : ℝ :=
  (h - coeff D z)^2 + α * ∑ i, z i
def optimum (D : Fin d → ℝ) (α h : ℝ) : ℝ := sInf
  {c | ∃ z : Fin d → ℝ, (∀ i, 0 ≤ z i) ∧ penalty D α h z = c}
def gain (α M h : ℝ) : ℝ := if M = 0 then 0 else relu (h-α/(2*M))^2

theorem sign_sq (σ : Bool) : sign σ ^ 2 = 1 := by cases σ <;> norm_num [sign]
theorem sign_abs (σ : Bool) : |sign σ| = 1 := by cases σ <;> norm_num [sign]
theorem sign_mul (σ : Bool) (x : ℝ) : sign σ * (sign σ * x) = x := by
  rw [← mul_assoc,← pow_two,sign_sq,one_mul]

theorem peak_ge (D : Fin d → ℝ) (σ : Bool) : 0 ≤ peak D σ :=
  le_csSup ((finite_range _).insert _).bddAbove (mem_insert _ _)
theorem peak_bound (D : Fin d → ℝ) (σ : Bool) (i : Fin d) : sign σ * D i ≤ peak D σ :=
  le_csSup ((finite_range _).insert _).bddAbove (mem_insert_of_mem _ ⟨i,rfl⟩)

theorem peak_atom {σ : Bool} (hp : peak D σ ≠ 0) : ∃ i, sign σ * D i = peak D σ :=
  (mem_insert_iff.mp ((insert_nonempty (0:ℝ) (range (fun i => sign σ * D i))).csSup_mem ((finite_range _).insert _))).resolve_left hp

theorem peak_pos {σ : Bool} : 0 < peak D σ ↔ σ ∈ signs D := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := peak_atom h.ne'
    exact ⟨i,hi.symm ▸ h⟩
  · rintro ⟨i,hi⟩
    exact hi.trans_le (peak_bound D σ i)

theorem peak_le (hd : legal D) (σ : Bool) : peak D σ ≤ 1 := by
  by_cases h : peak D σ = 0
  · rw [h]; norm_num
  obtain ⟨i,hi⟩ := peak_atom h
  rw [← hi]
  exact (le_abs_self _).trans (by rw [abs_mul,sign_abs,one_mul]; exact hd i)

theorem gain_vanish (ha : 0 < α) (hm : 0 ≤ M) (hh : h ≤ 0) : gain α M h = 0 := by
  unfold gain
  split
  · rfl
  rw [relu,max_eq_left (sub_nonpos.mpr (hh.trans (div_nonneg ha.le (by positivity))))]
  norm_num

theorem coeff_bound (D : Fin d → ℝ) (σ : Bool) {z : Fin d → ℝ} (hz : ∀ i, 0 ≤ z i) :
    sign σ * coeff D z ≤ peak D σ * ∑ i, z i := by
  rw [coeff,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (peak_bound D σ i) (hz _)

theorem scalar_lb (ha : 0 < α) (hm : 0 ≤ M) {x u v : ℝ} (hx : 0 ≤ x)
    (hv : 0 ≤ v) (hu : u ≤ M*v) :
    x^2 - gain α M x ≤ (x-u)^2 + α*v := by
  by_cases h : M = 0
  · rw [h,zero_mul] at hu
    simp only [gain,h,if_true]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx hu, sq_nonneg u,mul_nonneg ha.le hv]
  have hM := lt_of_le_of_ne hm (Ne.symm h)
  rw [gain,if_neg h]
  let t := α/(2*M)
  have ht : 2*t*u ≤ α*v := by
    have : 2*t*M = α := by unfold t; field_simp
    have hp : 0 ≤ t := by unfold t; positivity
    have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*t by positivity)
    rwa [← mul_assoc _ M v,this] at he
  rcases le_total t x with htx|htx
  · rw [relu,max_eq_right (sub_nonneg.mpr htx)]
    change x^2-(x-t)^2 ≤ _
    nlinarith only [sq_nonneg (x-t-u),ht]
  · rw [relu,max_eq_left (sub_nonpos.mpr htx)]
    rcases le_total u 0 with h₀|h₀
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx h₀,sq_nonneg u,mul_nonneg ha.le hv]
    · nlinarith only [mul_le_mul_of_nonneg_right htx h₀,ht,sq_nonneg u]

theorem penalty_lb (ha : 0 < α) {σ : Bool} (hh : 0 ≤ sign σ * h)
    (D : Fin d → ℝ) {z : Fin d → ℝ} (hz : ∀ i, 0 ≤ z i) :
    h^2-gain α (peak D σ) (sign σ*h) ≤ penalty D α h z := by
  have hl := scalar_lb ha (peak_ge D σ) hh (Finset.sum_nonneg (fun i _ => hz i))
    (coeff_bound D σ hz)
  rw [← mul_sub,mul_pow,mul_pow,sign_sq,one_mul,one_mul] at hl
  exact hl

theorem scalar_witness (α : ℝ) (hm : 0 < M) (x : ℝ) :
    ∃ z : ℝ, 0 ≤ z ∧ (x - M*z)^2 + α*z = x^2 - gain α M x := by
  rw [gain,if_neg hm.ne']
  rcases le_total (α/(2*M)) x with h|h
  · rw [relu,max_eq_right (sub_nonneg.mpr h)]
    refine ⟨(x-α/(2*M))/M,div_nonneg (sub_nonneg.mpr h) hm.le,?_⟩
    field_simp
    ring
  · refine ⟨0,le_rfl,?_⟩
    rw [relu,max_eq_left (sub_nonpos.mpr h)]
    ring

theorem exact_half (ha : 0 < α) {σ : Bool} (hh : 0 ≤ sign σ * h)
    (D : Fin d → ℝ) :
    IsLeast {c | ∃ z : Fin d → ℝ, (∀ i, 0 ≤ z i) ∧ penalty D α h z = c}
      (h^2-gain α (peak D σ) (sign σ*h)) := by
  constructor
  · by_cases h₀ : peak D σ = 0
    · exact ⟨0,by simp,by simp [penalty,coeff,gain,h₀]⟩
    obtain ⟨i,hi⟩ := peak_atom h₀
    obtain ⟨u,hu,he⟩ := scalar_witness α ((peak_ge D σ).lt_of_ne (Ne.symm h₀)) (sign σ*h)
    have hsq : (sign σ*h - peak D σ*u)^2 = (h-D i*u)^2 := by
      rw [← hi,mul_assoc,← mul_sub,mul_pow,sign_sq,one_mul]
    rw [hsq,mul_pow,sign_sq,one_mul] at he
    refine ⟨fun j => if j=i then u else 0,fun j => by dsimp; split <;> simp [hu],?_⟩
    simpa [penalty,coeff,mul_ite] using he
  · rintro _ ⟨z,hz,rfl⟩
    exact penalty_lb ha hh D hz

theorem exact_code (ha : 0 < α) (D : Fin d → ℝ) (h : ℝ) :
    optimum D α h = h^2-gain α (peak D true) h - gain α (peak D false) (-h) ∧
    ∃ z : Fin d → ℝ, (∀ i, 0 ≤ z i) ∧ penalty D α h z = optimum D α h := by
  have he : IsLeast {c | ∃ z : Fin d → ℝ, (∀ i, 0 ≤ z i) ∧ penalty D α h z = c}
      (h^2-gain α (peak D true) h - gain α (peak D false) (-h)) := by
    rcases le_total 0 h with hh|hh
    · rw [gain_vanish ha (peak_ge D false) (neg_nonpos.mpr hh),sub_zero]
      simpa [sign] using exact_half ha (σ := true) (h := h) (by simpa [sign] using hh) D
    · rw [gain_vanish ha (peak_ge D true) hh,sub_zero]
      simpa [sign] using exact_half ha (σ := false) (h := h) (by simpa [sign] using hh) D
  exact ⟨he.csInf_eq, by unfold optimum; rw [he.csInf_eq]; exact he.1⟩

theorem gain_cont (α M : ℝ) : Continuous (gain α M) := by
  unfold gain
  by_cases h : M = 0
  · simp [h]; exact continuous_const
  simp only [if_neg h]
  unfold relu
  fun_prop

theorem optimal_cont (ha : 0 < α) (D : Fin d → ℝ) : Continuous (optimum D α) := by
  rw [show optimum D α = fun h => h^2-gain α (peak D true) h - gain α (peak D false) (-h) by
    funext h; exact (exact_code ha D h).1]
  exact ((continuous_id.pow 2).sub (gain_cont _ _)).sub ((gain_cont _ _).comp continuous_neg)

#print axioms exact_code
#print axioms optimal_cont

end
end MAIS.AlignmentFrontier.Tied.Recovery
