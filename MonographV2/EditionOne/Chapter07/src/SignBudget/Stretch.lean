module

public import SignBudget.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

@[expose] public section

/-!
# Expanding the two intervals

The comparison is uniform over all feasible programs and therefore
persists for the infimum. No compactness of the parameter space is used.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
noncomputable section
namespace SignBudget

namespace Stretch

theorem dyadic_chebyshev (m : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ (Chebyshev.T ℝ (↑(2^m:ℕ))).eval (2*u-1) ∧
    (Chebyshev.T ℝ (↑(2^m:ℕ))).eval (2*u-1) ≤ u^(2*(2^m)^2 : ℕ) := by
  induction m with
  | zero =>
    norm_num [Chebyshev.T_one]
    constructor <;> nlinarith [sq_nonneg (u-1)]
  | succ m ih =>
    let y := (Chebyshev.T ℝ (↑(2^m:ℕ))).eval (2*u-1)
    have h₁ : 1 ≤ y := ih.1
    have h₂ : y ≤ u^(2*(2^m)^2 : ℕ) := ih.2
    have he : (2*(2^(m+1))^2 : ℕ) = (2*(2^m)^2)*4 := by
      rw [pow_succ 2 m]
      ring
    rw [he, pow_mul u, pow_succ 2 m, mul_comm (2^m:ℕ), Nat.cast_mul,
      Nat.cast_ofNat,Chebyshev.T_mul, Chebyshev.T_two, eval_comp]
    simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]
    change 1 ≤ 2*y^2-1 ∧ 2*y^2-1 ≤ _
    constructor
    · nlinarith
    · apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ y by linarith) h₂ 4)
      nlinarith [sq_nonneg (y^2-1)]

theorem absolute_extremal {n : ℕ} {P : Poly} {x : ℝ}
    (hx : 1 ≤ x) (hp : P.natDegree ≤ n)
    (hb : ∀ y ∈ Icc (-1:ℝ) 1, |P.eval y| ≤ 1) :
    |P.eval x| ≤ (Chebyshev.T ℝ (↑n)).eval x := by
  have hb' : ∀ y ∈ Icc (-1:ℝ) 1, |(-P).eval y| ≤ 1 := by
    intro y hy
    simpa only [eval_neg,abs_neg] using hb y hy
  have ha := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k:=0) hx (degree_le_of_natDegree_le hp) hb
  have he := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k:=0) hx (degree_le_of_natDegree_le (by simpa using hp :
      (-P).natDegree ≤ n)) hb'
  simp only [Function.iterate_zero_apply,eval_neg] at ha he
  exact abs_le.mpr ⟨by linarith,ha⟩

theorem expand_poly {m : ℕ} {P : Poly} {a b u ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hp : P.natDegree ≤ 2^m) (he : 0 < ε)
    (hb : ∀ y ∈ Icc (0:ℝ) a, |P.eval y| ≤ ε)
    (hu : u ∈ Icc (0:ℝ) b) :
    |P.eval u| ≤ (b/a)^(2*(2^m)^2 : ℕ)*ε := by
  rcases le_total u a with h | h
  · exact (hb u ⟨hu.1,h⟩).trans
      (le_mul_of_one_le_left he.le (one_le_pow₀ ((one_le_div ha).mpr hab)))
  let A : Poly := C (a/2)*(X+1)
  let Q : Poly := C ε⁻¹ * P.comp A
  have hA : A.natDegree ≤ 1 := by unfold A;compute_degree!
  have hQ : Q.natDegree ≤ 2^m := by
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hp hA).trans (by simp))
  have hfit : ∀ y ∈ Icc (-1:ℝ) 1, |Q.eval y| ≤ 1 := by
    intro y hy
    have ha' : A.eval y = a/2*(y+1) := by simp [A]
    have hym : A.eval y ∈ Icc (0:ℝ) a := by
      rw [ha']
      constructor <;> nlinarith [hy.1,hy.2]
    rw [show Q = C ε⁻¹ * P.comp A from rfl,eval_mul,eval_C,eval_comp,abs_mul,
      abs_inv,abs_of_pos he,inv_mul_le_iff₀ he,mul_one]
    exact hb _ hym
  have hr : 1 ≤ u/a := (one_le_div ha).mpr h
  have hl := absolute_extremal (show 1 ≤ 2*(u/a)-1 by linarith) hQ hfit
  have h' := hl.trans (dyadic_chebyshev m hr).2
  have hA' : A.eval (2*(u/a)-1) = u := by
    simp only [A,eval_mul,eval_C,eval_add,eval_X,eval_one]
    field_simp
    ring
  rw [show Q = C ε⁻¹ * P.comp A from rfl,eval_mul,eval_C,eval_comp,hA',abs_mul,
    abs_inv,abs_of_pos he,inv_mul_le_iff₀ he] at h'
  rw [mul_comm _ ε]
  exact h'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ u/a)
      (div_le_div_of_nonneg_right hu.2 ha.le) _) he.le)

theorem expand_fits {m : ℕ} {P : Poly} {a b ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hp : P.natDegree ≤ 2^m) (he : 0 < ε) (hf : Fits P (1-a) ε) :
    Fits P (1-b) ((b/a)^(2*(2^m)^2 : ℕ)*ε) := by
  have hr : 1 ≤ b/a := (one_le_div ha).mpr hab
  refine ⟨mul_nonneg (pow_nonneg (by linarith) _) he.le,?_⟩
  let U : Poly := P.comp (1-X)-1
  let V : Poly := P.comp (X-1)+1
  have hU : U.natDegree ≤ 2^m := by
    have h : (1-X:Poly).natDegree ≤ 1 := by compute_degree!
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_comp_le.trans ((Nat.mul_le_mul hp h).trans (by simp)))
      (by simp)
  have hV : V.natDegree ≤ 2^m := by
    have h : (X-1:Poly).natDegree ≤ 1 := by compute_degree!
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_comp_le.trans ((Nat.mul_le_mul hp h).trans (by simp)))
      (by simp)
  have hh : ∀ t ∈ Icc (0:ℝ) a, |U.eval t| ≤ ε ∧ |V.eval t| ≤ ε := by
    intro t ht
    have hv := hf.2 (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simpa only [U,V,eval_sub,eval_add,eval_one,eval_X,eval_comp,neg_sub] using hv
  intro x hx
  have ht : 1-x ∈ Icc (0:ℝ) b := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hu := expand_poly ha hab hU he (fun y hy => (hh y hy).1) ht
  have hv := expand_poly ha hab hV he (fun y hy => (hh y hy).2) ht
  simpa only [U,V,eval_sub,eval_add,eval_comp,eval_X,eval_one,sub_sub_cancel,
    show (1:ℝ)-x-1 = -x by ring] using And.intro hu hv

theorem antitone (m : ℕ) : Antitone (E m) := by
  intro a b hab
  apply le_E
  intro P hP ε he
  exact E_le hP ⟨he.1,fun y hy => he.2 y ⟨hab.trans hy.1, hy.2⟩⟩

end Stretch

/-- Widening both intervals from length `a` to `b` costs a factor
bounded by an explicit power of the ratio of lengths. -/
theorem stretch (m : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (_hb : b ≤ 1) :
    E m (1-b) ≤ (b/a)^(2*(2^m)^2 : ℕ) * E m (1-a) := by
  let K := (b/a)^(2*(2^m)^2 : ℕ)
  have hK : 0 < K := pow_pos (div_pos (ha.trans_le hab) ha) _
  rw [mul_comm,← div_le_iff₀ hK]
  apply le_E
  intro P hP ε he
  by_contra! h
  let η := (ε+E m (1-b)/K)/2
  have h₁ : ε < η := by unfold η; linarith
  have h₂ : η < E m (1-b) / K := by unfold η;linarith
  have hfit : Fits P (1-a) η :=
    ⟨he.1.trans h₁.le,fun y hy =>
      ⟨(he.2 y hy).1.trans h₁.le,(he.2 y hy).2.trans h₁.le⟩⟩
  have he' : E m (1-b) ≤ K*η :=
    E_le hP (Stretch.expand_fits ha hab hP.bound (he.1.trans_lt h₁) hfit)
  linarith [(lt_div_iff₀ hK).mp h₂]

namespace Stretch

theorem ratio_pair (m : ℕ) {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    let K := (max (1-a) (1-b) / min (1-a) (1-b))^(2*(2^m)^2 : ℕ)
    E m a / K ≤ E m b ∧ E m b ≤ K * E m a := by
  have ha' : 0 < 1-a := by linarith [ha.2]
  have hb' : 0 < 1-b := by linarith [hb.2]
  have hna : 0 ≤ E m a := le_E fun _ _ _ h => h.1
  dsimp only
  rcases le_total (1-a) (1-b) with h | h
  · rw [max_eq_right h,min_eq_left h]
    have h₁ := stretch m ha' h (by linarith [hb.1])
    rw [sub_sub_cancel,sub_sub_cancel] at h₁
    exact ⟨le_trans (div_le_self hna (one_le_pow₀ ((one_le_div ha').mpr h)))
      (antitone m (by linarith)), h₁⟩
  · rw [max_eq_left h,min_eq_right h]
    have h₁ := stretch m hb' h (by linarith [ha.1])
    rw [sub_sub_cancel,sub_sub_cancel] at h₁
    rw [div_le_iff₀ (by positivity)]
    refine ⟨by linarith,?_⟩
    exact le_trans (antitone m (by linarith))
      (le_mul_of_one_le_left hna (one_le_pow₀ ((one_le_div hb').mpr h)))

end Stretch

/-- The input-gap error curve is continuous for every fixed budget. -/
theorem continuous_error (m : ℕ) : ContinuousOn (E m) (Ioo (0:ℝ) 1) := by
  intro x hx
  let K := fun y : ℝ => (max (1-x) (1-y) / min (1-x) (1-y))^(2*(2^m)^2 : ℕ)
  have hx' : 0 < 1-x := by linarith [hx.2]
  have hden : min (1-x) (1-x) ≠ 0 := by simpa using hx'.ne'
  have hK : ContinuousAt K x := by
    unfold K
    apply ContinuousAt.pow
    fun_prop (disch := exact hden)
  have hKx : K x = 1 := by simp [K,div_self hx'.ne']
  have h₁ : Tendsto (fun y => E m x / K y) (𝓝 x) (𝓝 (E m x)) := by
    have h := (continuousAt_const (y:=E m x)).div hK (by rw [hKx];norm_num)
    change ContinuousAt (fun y => E m x / K y) x at h
    simpa only [ContinuousAt,hKx,div_one] using h
  have h₂ : Tendsto (fun y => K y * E m x) (𝓝 x) (𝓝 (E m x)) := by
    have h := hK.mul (continuousAt_const (y:=E m x))
    change ContinuousAt (fun y => K y * E m x) x at h
    simpa only [ContinuousAt,hKx,one_mul] using h
  apply ContinuousAt.continuousWithinAt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (Stretch.ratio_pair m hx hy).1
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (Stretch.ratio_pair m hx hy).2

end SignBudget
