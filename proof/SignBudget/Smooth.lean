module

public import SignBudget.Bell
public import SignBudget.Stretch
public import SignBudget.DegreeBound

@[expose] public section

/-!
# Smoothing relative estimates by a positive polynomial quotient
-/

set_option autoImplicit false
open Set Finset
noncomputable section
namespace SignBudget.Bell

def node (r : ℝ) (j : ℕ) := (r^j)⁻¹
def factor (m : ℕ) (r : ℝ) := r^(2*(2^m)^2+2^m : ℕ)
def smooth (r h q : ℝ) (D J : ℕ) (b : ℕ → ℝ) :=
  h^q * average J (weight r h D J) b

def scaleError (m : ℕ) (q h : ℝ) := h^q / E m (1-h)

variable {m D J i j : ℕ} {r h q ξ ε a b K : ℝ}

theorem error_zero (m : ℕ) : E m 0 = 1 := by
  apply le_antisymm
  · exact E_le (feasible_zero m) ⟨zero_le_one,by simp⟩
  · apply le_E
    intro P _ t ht
    obtain ⟨hl,hr⟩ := ht.2 0 ⟨le_rfl,zero_le_one⟩
    rw [abs_le] at hl
    rw [neg_zero,abs_le] at hr
    linarith [hl.1,hr.2]

theorem error_pos (m : ℕ) (hh : 0 < h) (h1 : h ≤ 1) : 0 < E m (1-h) := by
  rcases h1.eq_or_lt with heq|hlt
  · rw [heq,sub_self,error_zero]; norm_num
  · refine lt_of_lt_of_le ?_ (degree_lower m (by linarith : 0 < 1-h) (by linarith))
    exact pow_pos (div_pos (by linarith) (by linarith)) _

theorem scale_pos (m : ℕ) (q : ℝ) (hh : 0 < h) (h1 : h ≤ 1) :
    0 < scaleError m q h :=
  div_pos (Real.rpow_pos_of_pos hh _) (error_pos _ hh h1)

theorem node_pos (hr : 1 < r) (j : ℕ) : 0 < node r j :=
  inv_pos.mpr (pow_pos (by linarith) _)

theorem node_le (hr : 1 < r) (j : ℕ) : node r j ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ hr.le)

theorem factor_le (m : ℕ) (hr : 1 < r) : 1 ≤ factor m r := one_le_pow₀ hr.le

theorem ordered_scales (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hq : 1 ≤ q) (hQ : q ≤ (2:ℝ)^m) (hK : 1 ≤ K) (hbK : b ≤ a*K) :
    scaleError m q a ≤ factor m K * scaleError m q b ∧
    scaleError m q b ≤ factor m K * scaleError m q a := by
  have hp := ha.trans_le hab
  have he := error_pos m ha (hab.trans hb)
  have he' := error_pos m hp hb
  have hxp := Real.rpow_pos_of_pos ha q
  have hxp' := Real.rpow_pos_of_pos hp q
  have hK' : 0 < K := by linarith
  have hx : b/a ≤ K := (div_le_iff₀ ha).mpr (by linarith)
  have hf : 0 < factor m K := pow_pos hK' _
  constructor
  · have hstep : E m (1-b) ≤ factor m K * E m (1-a) := by
      apply (stretch m ha hab hb).trans
      apply mul_le_mul_of_nonneg_right _ he.le
      apply le_trans (pow_le_pow_left₀ (div_pos hp ha).le hx _)
      exact pow_le_pow_right₀ hK (Nat.le_add_right _ _)
    have hra := Real.rpow_le_rpow ha.le hab (show 0 ≤ q by linarith)
    rw [scaleError,scaleError,← mul_div_assoc,div_le_div_iff₀ he he']
    apply le_trans (mul_le_mul hra hstep he'.le hxp'.le)
    exact le_of_eq (by ring)
  · have hstep : b^q ≤ factor m K*a^q := by
      rw [←div_le_iff₀ hxp,← Real.div_rpow hp.le ha.le]
      apply le_trans (Real.rpow_le_rpow (div_pos hp ha).le hx (show 0 ≤ q by linarith))
      apply le_trans (Real.rpow_le_rpow_of_exponent_le hK hQ)
      have heq : (2:ℝ)^m = ↑(2^m:ℕ) := by push_cast; rfl
      rw [heq, Real.rpow_natCast]
      exact pow_le_pow_right₀ hK (Nat.le_add_left _ _)
    have hmono : E m (1-a) ≤ E m (1-b) := Stretch.antitone m (by linarith)
    rw [scaleError,scaleError,← mul_div_assoc,div_le_div_iff₀ he' he]
    exact mul_le_mul hstep hmono he.le (mul_pos hf hxp).le

theorem scale_control (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1)
    (hq : 1 ≤ q) (hQ : q ≤ (2:ℝ)^m) (hK : 1 ≤ K)
    (haK : a ≤ b*K) (hbK : b ≤ a*K) :
    scaleError m q a / scaleError m q b ∈ Icc (factor m K)⁻¹ (factor m K) := by
  have h₁ := scale_pos m q ha ha'
  have h₂ := scale_pos m q hb hb'
  have hf : 0 < factor m K := pow_pos (by linarith) _
  have he : scaleError m q a ≤ factor m K * scaleError m q b ∧
      scaleError m q b ≤ factor m K * scaleError m q a := by
    rcases le_total a b with hab|hba
    · exact ordered_scales ha hab hb' hq hQ hK hbK
    · exact (ordered_scales hb hba ha' hq hQ hK haK).symm
  exact ⟨(le_div_iff₀ h₂).mpr ((inv_mul_le_iff₀ hf).mpr he.2),
    (div_le_iff₀ h₂).mpr he.1⟩

theorem box_mul {u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Icc a⁻¹ a) (hv : v ∈ Icc b⁻¹ b) :
    u*v ∈ Icc (a*b)⁻¹ (a*b) := by
  refine ⟨?_, mul_le_mul hu.2 hv.2 ((inv_pos.mpr hb).le.trans hv.1) ha.le⟩
  rw [mul_inv]
  exact mul_le_mul hu.1 hv.1 (inv_pos.mpr hb).le ((inv_pos.mpr ha).le.trans hu.1)

theorem box_div {u v : ℝ} (ha : 0 < a) (hu : u ∈ Icc a⁻¹ a) (hv : v ∈ Icc a⁻¹ a) :
    u/v ∈ Icc (a^2)⁻¹ (a^2) := by
  have hp := (inv_pos.mpr ha).trans_le hv.1
  rw [div_eq_mul_inv,sq]
  exact box_mul ha ha hu
    ⟨(inv_le_inv₀ ha hp).mpr hv.2,by simpa using
      (inv_le_inv₀ hp (inv_pos.mpr ha)).mpr hv.1⟩

theorem node_bound (hr : 1 < r) (i j : ℕ) :
    node r i ≤ node r j*r^(gap j i) := by
  have hp : 0 < r := by linarith
  rw [node,node,inv_mul_eq_div,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),
    ←pow_add]
  exact pow_le_pow_right₀ hr.le (by unfold gap;omega)

theorem samples_control {u v : ℝ} (hr : 1 < r) (hξ : 1 ≤ ξ)
    (hq : 1 ≤ q) (hQ : q ≤ (2:ℝ)^m)
    (hu : u*scaleError m q (node r j) ∈ Icc ξ⁻¹ ξ)
    (hv : v*scaleError m q (node r i) ∈ Icc ξ⁻¹ ξ) :
    u/v ∈ Icc (ξ^2 * factor m r^(gap j i))⁻¹ (ξ^2 * factor m r^(gap j i)) := by
  have hp : 0 < ξ := by linarith
  have hi := scale_pos m q (node_pos hr i) (node_le hr i)
  have hj := scale_pos m q (node_pos hr j) (node_le hr j)
  have hq₁ := scale_control (node_pos hr i) (node_le hr i)
    (node_pos hr j) (node_le hr j) hq hQ
    (one_le_pow₀ hr.le (n:=gap j i)) (node_bound hr i j)
    (by rw [show gap j i = gap i j by unfold gap; omega]; exact node_bound hr j i)
  have heq : factor m (r^(gap j i)) = (factor m r)^(gap j i) := by
    unfold factor
    generalize (2*(2^m)^2+2^m:ℕ) = n
    rw [←pow_mul,←pow_mul,mul_comm]
  rw [heq] at hq₁
  have hpos : 0 < factor m r^(gap j i) :=
    pow_pos (lt_of_lt_of_le zero_lt_one (factor_le m hr)) _
  have h₁ := box_mul (pow_pos hp 2) hpos (box_div hp hu hv) hq₁
  have hv' : 0 < v := pos_of_mul_pos_left
    ((inv_pos.mpr hp).trans_le hv.1) hi.le
  have he : u / v =
      (u*scaleError m q (node r j) / (v*scaleError m q (node r i))) *
      (scaleError m q (node r i) / scaleError m q (node r j)) := by
    field_simp
  rw [he]
  exact h₁

theorem peak_control {v : ℝ} (hr : 1 < r) (hh : 0 < h) (h1 : h ≤ 1)
    (hξ : 1 ≤ ξ) (hq : 1 ≤ q) (hQ : q ≤ (2:ℝ)^m) (hi : i ≤ J)
    (hl : i ≠ 0 → (r^i*h)^2 ≤ r) (hu : i < J → 1 ≤ r*(r^i*h)^2)
    (hv : v*scaleError m q (node r i) ∈ Icc ξ⁻¹ ξ)
    (ht : i = J → h ≤ node r J → v*scaleError m q h ∈ Icc ξ⁻¹ ξ) :
    v*scaleError m q h ∈ Icc (ξ*factor m r)⁻¹ (ξ*factor m r) := by
  have hξ' : 0 < ξ := by linarith
  have hp : 0 < r := by linarith
  have hf := factor_le m hr
  have hf' : 0 < factor m r := by linarith
  by_cases he : i = J ∧ h ≤ node r J
  · have hle := le_mul_of_one_le_right hξ'.le hf
    exact ⟨((inv_le_inv₀ (mul_pos hξ' hf') hξ').mpr hle).trans (ht he.1 he.2).1,
      (ht he.1 he.2).2.trans hle⟩
  have hratio : h ≤ node r i*r := by
    unfold node
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    by_cases hz : i = 0
    · rw [hz,pow_zero,mul_one];linarith
    have hsq := hl hz
    have hvp := mul_pos (pow_pos hp i) hh
    rw [mul_comm]
    exact le_of_sq_le_sq (by nlinarith) hp.le
  have hratio' : node r i ≤ h*r := by
    unfold node
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    rcases hi.eq_or_lt with heq|hlt
    · have hlt' : node r i < h := by
        by_contra! hge
        exact he ⟨heq,heq ▸ hge⟩
      unfold node at hlt'
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mp (hlt'.le.trans
        (le_mul_of_one_le_right hh.le hr.le))
    · have hb := mul_le_mul_of_nonneg_left (hu hlt) hp.le
      have hsq : 1^2 ≤ (h*r*r^i)^2 := by linarith
      exact le_of_sq_le_sq hsq (by positivity)
  have hv' := box_mul hξ' hf' hv
    (scale_control hh h1 (node_pos hr i) (node_le hr i) hq hQ hr.le hratio hratio')
  have heq : v*scaleError m q (node r i)*(scaleError m q h / scaleError m q (node r i)) =
      v*scaleError m q h := by
    have := scale_pos m q (node_pos hr i) (node_le hr i)
    field_simp
  rw [heq] at hv'
  exact hv'

/-- Relative envelopes hold in both directions after averaging. -/
theorem average_sandwich {w e : ℕ → ℝ} {A c R : ℝ}
    (hi : i ≤ J) (hw : ∀ j, j ≤ J → 0 < w j)
    (ha : 0 < A) (hc : 1 ≤ c) (hε : 0 < ε)
    (hR₁ : 2*c ≤ R) (hR₂ : 8*c^2 ≤ ε * R)
    (he : ∀ j, j ≤ J → e j ∈ Icc (A*c^(gap j i))⁻¹ (A*c^(gap j i)))
    (hr : ∀ j, j ≤ J → w j * R^(gap j i*(gap j i-1)) ≤ w i) :
    average J w e ∈ Icc (A*(c+ε))⁻¹ (A*(c+ε)) := by
  let K := A*(c+ε)
  have hcp : 0 < c := by linarith
  have hK : 0 < K := by unfold K; positivity
  have hp (j) (hj : j ≤ J) : 0 < e j :=
    (by positivity : 0 < (A*c^(gap j i))⁻¹).trans_le (he j hj).1
  have hu := average_le hi hw ha.le hc hε hR₁ hR₂
    (fun j hj => (he j hj).2) hr
  have hq : average J w (fun j => (e j)⁻¹) ≤ K := by
    apply average_le hi hw ha.le hc hε hR₁ hR₂ _ hr
    intro j hj
    simpa using (inv_le_inv₀ (hp j hj) (by positivity)).mpr (he j hj).1
  have hsum : 2*K ≤ average J w (fun j => (e j)⁻¹) + K^2 * average J w e := by
    unfold average
    rw [←mul_div_assoc,←add_div,le_div_iff₀ (mass_pos hw),mul_sum,mul_sum,
      ←sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hpj := hp j hj'
    have hterm : 2*K ≤ (e j)⁻¹ + K^2 * (e j) := by
      apply le_of_mul_le_mul_right _ hpj
      rw [add_mul,inv_mul_cancel₀ hpj.ne']
      linarith [sq_nonneg (K*e j-1)]
    linarith [mul_le_mul_of_nonneg_left hterm (hw j hj').le]
  refine ⟨?_,hu⟩
  change K⁻¹ ≤ _
  rw [inv_le_iff_one_le_mul₀ hK]
  apply le_of_mul_le_mul_right _ hK
  linarith

theorem smooth_bound (m D J : ℕ) {r h q ξ ε : ℝ} {b : ℕ → ℝ}
    (hD : 0 < D) (hr : 1 < r) (hh : 0 < h) (h1 : h ≤ 1)
    (hq : 1 ≤ q) (hQ : q ≤ (2:ℝ)^m) (hξ : 1 ≤ ξ) (hε : 0 < ε)
    (hR₁ : 2*factor m r ≤ r^D) (hR₂ : 8*(factor m r)^2 ≤ ε*r^D)
    (samples : ∀ j, j ≤ J → b j * node r j^q / E m (1-node r j) ∈ Icc ξ⁻¹ ξ)
    (tail : ∀ x : ℝ, 0 < x → x ≤ node r J →
      b J*x^q / E m (1-x) ∈ Icc ξ⁻¹ ξ) :
    let K := ξ^3*factor m r*(factor m r+ε)
    smooth r h q D J b / E m (1-h) ∈ Icc K⁻¹ K := by
  dsimp only
  obtain ⟨i,hi,hl,hu,hdec⟩ := exists_peak D J hD hr hh
  have hξ' : 0 < ξ := by linarith
  have hf := factor_le m hr
  have hfp : 0 < factor m r := by linarith
  have hs (j) (hj : j ≤ J) : b j * scaleError m q (node r j) ∈ Icc ξ⁻¹ ξ := by
    rw [scaleError,← mul_div_assoc]
    exact samples j hj
  have hpi := hs i hi
  have hbi : 0 < b i := pos_of_mul_pos_left
    ((inv_pos.mpr hξ').trans_le hpi.1)
    (scale_pos m q (node_pos hr i) (node_le hr i)).le
  have hpk := peak_control hr hh h1 hξ hq hQ hi hl hu hpi (by
    intro e he
    rw [e,scaleError,← mul_div_assoc]
    exact tail h hh he)
  let e := fun j => b j * scaleError m q h
  let A := ξ^3*factor m r
  have ha : 0 < A := by unfold A;positivity
  have he (j) (hj : j ≤ J) :
      e j ∈ Icc (A*factor m r^(gap j i))⁻¹ (A*factor m r^(gap j i)) := by
    have hji := samples_control hr hξ hq hQ (hs j hj) hpi
    have hl' := box_mul (by positivity) (by positivity) hji hpk
    have hw : ξ^2 * factor m r^(gap j i) * (ξ*factor m r) =
        A*factor m r^(gap j i) := by unfold A; ring
    rw [hw,←mul_assoc,div_mul_cancel₀ _ hbi.ne'] at hl'
    exact hl'
  have hw := fun j (_ : j ≤ J) => weight_pos (by linarith : 0 < r) hh D J j
  have hfinal := average_sandwich hi hw ha hf hε hR₁ hR₂ he hdec
  have heq : smooth r h q D J b / E m (1-h) =
      average J (weight r h D J) e := by
    unfold smooth average e scaleError
    simp_rw [←mul_assoc]
    rw [←sum_mul]
    ring
  rw [heq]
  exact hfinal

end SignBudget.Bell
