module

public import TensorFrontiers.TR19.Menu.Rotation
public import TensorFrontiers.TR19.Extension.Permutation

/-!
# Avoiding finitely many maximizing directions

Starting at a minimizing tensor, rotate the first mode in a plane through
one prescribed input. Two opposite small rotations cannot both preserve
the maximizing absolute value. Strict inequalities for the earlier inputs
persist by continuity, so induction handles the entire menu.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open Extension Pencil Rotation Filter Topology
open scoped Matrix

variable {d k : ℕ} (n : Fin d → ℕ)

namespace Avoidance

private def deform (x y : Fin k → ℝ) (t : ℝ) (T : Tensor (prepend k n)) :
    Tensor (prepend k n) :=
  stack k n (fun j b => turn x y (-t) (fiber k n T b) j)

private theorem deform_fiber (x y : Fin k → ℝ) (t : ℝ) (T : Tensor (prepend k n))
    (b : Index n) :
    fiber k n (deform n x y t T) b = turn x y (-t) (fiber k n T b) := by
  ext j
  exact congrFun (slice_stack k n (fun l a => turn x y (-t) (fiber k n T a) l) j) b

private theorem deform_zero (x y : Fin k → ℝ) (T : Tensor (prepend k n)) :
    deform n x y 0 T = T := by
  funext a
  obtain ⟨⟨j,b⟩,rfl⟩ := (idx k n).surjective a
  change fiber k n (deform n x y 0 T) b j = _
  rw [deform_fiber, neg_zero, turn_zero]
  rfl

private theorem continuous_deform (x y : Fin k → ℝ) (T : Tensor (prepend k n)) :
    Continuous (fun t => deform n x y t T) := by
  apply continuous_pi
  intro a
  obtain ⟨⟨j,b⟩,rfl⟩ := (idx k n).surjective a
  change Continuous (fun t => fiber k n (deform n x y t T) b j)
  simp_rw [deform_fiber]
  exact (continuous_apply j).comp ((continuous_turn x y (fiber k n T b)).comp continuous_neg)

private theorem contract_deform (x y : Fin k → ℝ) (t : ℝ) (T : Tensor (prepend k n))
    (v : Fin k → ℝ) (z : Inputs n) :
    contract (prepend k n) (deform n x y t T) (args k n (v,z)) =
      contract (prepend k n) T (args k n (turn x y t v,z)) := by
  rw [contract_fiber, contract_fiber]
  apply Finset.sum_congr rfl
  intro b _
  rw [deform_fiber, turn_adjoint]

private theorem contract_pair {x y : Fin k → ℝ} (hx : vecSq x = 1) (ho : x ⬝ᵥ y = 0)
    (t : ℝ) (T : Tensor (prepend k n)) (z : Inputs n) :
    contract (prepend k n) (deform n x y t T) (args k n (x,z)) +
      contract (prepend k n) (deform n x y (-t) T) (args k n (x,z)) =
        2 * c t * contract (prepend k n) T (args k n (x,z)) := by
  have hc : c (-t) = c t := by simp [c]
  have hs : s (-t) = -s t := by simp [s, neg_div]
  rw [contract_deform, contract_deform, turn_prescribed hx ho, turn_prescribed hx ho,
    hc, hs, contract_slice, contract_slice, contract_slice, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- All unit contractions are bounded by the sharp ratio. -/
def Optimal (T : Tensor n) : Prop :=
  frobSq n T = 1 ∧ ∀ z, unitInputs n z → |contract n T z| ≤ tau n

private theorem preserves {x y : Fin k → ℝ} (hx : vecSq x = 1) (hy : vecSq y = 1)
    (ho : x ⬝ᵥ y = 0) (t : ℝ) {T : Tensor (prepend k n)} (hT : Optimal (prepend k n) T) :
    Optimal (prepend k n) (deform n x y t T) := by
  constructor
  · rw [frobSq_fiber]
    simp_rw [deform_fiber, turn_unit hx hy ho]
    rw [← frobSq_fiber]
    exact hT.1
  · intro u hu
    obtain ⟨⟨v,z⟩,rfl⟩ := (args k n).surjective u
    obtain ⟨hv,hz⟩ := (unit_args _ _ _ _).mp hu
    rw [contract_deform]
    exact hT.2 _ ((unit_args _ _ _ _).mpr ⟨(turn_unit hx hy ho t v).trans hv,hz⟩)

private theorem opposite {u v q t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hq : q ≠ 0) (h : u + v = 2 * c t * q) : |u| ≠ |q| ∨ |v| ≠ |q| := by
  obtain ⟨hc,hc'⟩ := c_strict ht ht'
  by_contra! hboth
  have he : u / q + v / q = 2 * c t := by
    rw [← add_div, h, mul_div_cancel_right₀ _ hq]
  rcases abs_eq_abs.mp hboth.1 with hu|hu <;>
    rcases abs_eq_abs.mp hboth.2 with hv|hv <;>
    rw [hu,hv] at he <;> simp only [neg_div, div_self hq] at he <;> linarith

private theorem small_opposite {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ t, 0 < t ∧ t < 1 ∧ P t ∧ P (-t) := by
  have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).neg
  have h1 := (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).and (h.and (ht.eventually h))
  have hpos : ∀ᶠ (t : ℝ) in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hpos.and (h1.filter_mono nhdsWithin_le_nhds)).exists

private theorem persist (x y : Fin k → ℝ) (T : Tensor (prepend k n))
    (D : Finset (Inputs (prepend k n)))
    (h : ∀ u ∈ D, |contract (prepend k n) T u| < tau (prepend k n)) :
    ∀ᶠ t in 𝓝 0, ∀ u ∈ D, |contract (prepend k n) (deform n x y t T) u| < tau (prepend k n) := by
  apply (eventually_all_finset D).mpr
  intro u hu
  have hc : Continuous (fun B : Tensor (prepend k n) => |contract (prepend k n) B u|) := by
    unfold contract
    fun_prop
  have ht : Continuous (fun t => |contract (prepend k n) (deform n x y t T) u|) :=
    hc.comp (continuous_deform n x y T)
  exact (ht.tendsto 0).eventually_lt_const (by rw [deform_zero]; exact h u hu)

private theorem insert_step (hk : 2 ≤ k) (hn : ∀ i, 0 < n i)
    (T : Tensor (prepend k n)) (hT : Optimal (prepend k n) T)
    (D : Finset (Inputs (prepend k n))) (v : Inputs (prepend k n))
    (hD : ∀ u ∈ D, |contract (prepend k n) T u| < tau (prepend k n))
    (hv : unitInputs (prepend k n) v) :
    ∃ U, Optimal (prepend k n) U ∧
      (∀ u ∈ D, |contract (prepend k n) U u| < tau (prepend k n)) ∧
      |contract (prepend k n) U v| < tau (prepend k n) := by
  rcases (hT.2 v hv).lt_or_eq with hlt|he
  · exact ⟨T,hT,hD,hlt⟩
  obtain ⟨⟨x,z⟩,rfl⟩ := (args k n).surjective v
  have hx := ((unit_args _ _ _ _).mp hv).1
  obtain ⟨y,hy,ho⟩ := perpendicular hk x hx
  obtain ⟨t,ht,ht',hplus,hminus⟩ := small_opposite (persist n x y T D hD)
  have hn' := prepend_pos (show 0 < k by omega) hn
  have hq : contract (prepend k n) T (args k n (x,z)) ≠ 0 :=
    abs_pos.mp ((tau_pos _ hn').trans_eq he.symm)
  rcases opposite ht ht' hq (contract_pair n hx ho t T z) with hne|hne
  · have hopt := preserves n hx hy ho t hT
    exact ⟨_,hopt,hplus,(hopt.2 _ hv).lt_of_ne (by rwa [← he])⟩
  · have hopt := preserves n hx hy ho (-t) hT
    exact ⟨_,hopt,hminus,(hopt.2 _ hv).lt_of_ne (by rwa [← he])⟩

/-- Any finite collection of directions can be avoided by a minimizing
tensor if the leading mode has at least two coordinates. -/
theorem leading (hk : 2 ≤ k) (hn : ∀ i, 0 < n i)
    (D : Finset (Inputs (prepend k n))) (hD : ∀ x ∈ D, unitInputs (prepend k n) x) :
    ∃ T, Optimal (prepend k n) T ∧
      ∀ x ∈ D, |contract (prepend k n) T x| < tau (prepend k n) := by
  classical
  have hn' := prepend_pos (show 0 < k by omega) hn
  induction D using Finset.induction_on with
  | empty =>
    obtain ⟨T,hT,he⟩ := tau_attained _ hn'
    refine ⟨T,⟨hT,fun x hx => ?_⟩,by simp⟩
    exact (abs_contract_le_spectral _ hn' T x hx).trans_eq he
  | @insert x D _ ih =>
    obtain ⟨T,hT,ht⟩ := ih (fun y hy => hD y (Finset.mem_insert_of_mem hy))
    obtain ⟨U,hU,hD',hx'⟩ := insert_step n hk hn T hT D x ht (hD _ (Finset.mem_insert_self ..))
    refine ⟨U,hU,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx'
    · exact hD' _ hy

private theorem reindex {e : ℕ} (m : Fin e → ℕ) (hm : ∀ i, 0 < m i)
    (h : ModePermutation m n)
    (havoid : ∀ D : Finset (Inputs m), (∀ x ∈ D, unitInputs m x) →
      ∃ T, Optimal m T ∧ ∀ x ∈ D, |contract m T x| < tau m)
    (D : Finset (Inputs n)) (hD : ∀ x ∈ D, unitInputs n x) :
    ∃ T, Optimal n T ∧ ∀ x ∈ D, |contract n T x| < tau n := by
  classical
  have htau := h.tau_eq hm
  obtain ⟨σ,hσ⟩ := h
  let E : Index m ≃ Index n := Equiv.piCongr σ (fun i => finCongr (hσ i))
  let pull (y : Inputs n) : Inputs m := fun i j => y (σ i) (finCongr (hσ i) j)
  have hu (y : Inputs n) (hy : unitInputs n y) : unitInputs m (pull y) := by
    intro i
    exact ((finCongr (hσ i)).sum_comp (fun j => y (σ i) j ^ 2)).trans (hy (σ i))
  have huu : ∀ x ∈ D.image pull, unitInputs m x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hu _ (hD y hy)
  obtain ⟨B,hB,hgood⟩ := havoid _ huu
  let T : Tensor n := fun b => B (E.symm b)
  have he (a : Index m) (i : Fin e) : E a (σ i) = finCongr (hσ i) (a i) :=
    Equiv.piCongr_apply_apply (W := fun i => Fin (m i)) (Z := fun j => Fin (n j))
      σ (fun i => finCongr (hσ i)) a i
  have hc (y : Inputs n) : contract n T y = contract m B (pull y) := by
    unfold contract
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    simp only [T, Equiv.symm_apply_apply]
    rw [← σ.prod_comp]
    simp only [he]
    rfl
  refine ⟨T,⟨(E.symm.sum_comp (fun b => B b ^ 2)).trans hB.1, ?_⟩, ?_⟩
  · intro y hy
    rw [hc, ← htau]
    exact hB.2 _ (hu y hy)
  · intro y hy
    rw [hc, ← htau]
    exact hgood _ (Finset.mem_image_of_mem pull hy)

/-- Avoidance works on any mode of size at least two. -/
theorem finite (hn : ∀ i, 0 < n i) (hbig : ∃ i, 2 ≤ n i)
    (D : Finset (Inputs n)) (hD : ∀ x ∈ D, unitInputs n x) :
    ∃ T, Optimal n T ∧ ∀ x ∈ D, |contract n T x| < tau n := by
  obtain ⟨i,hi⟩ := hbig
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨m,hm⟩ := ModePermutation.first n i
    have hp := hm.positive hn
    have htail : ∀ j, 0 < m j := fun j => hp j.succ
    exact reindex n _ hp hm.symm (leading m hi htail) D hD

end Avoidance

end TensorFrontiers.TR19.Menu
