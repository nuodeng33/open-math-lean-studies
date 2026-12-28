module

public import StructureCompetition.BinaryMode.Augment

/-! A constructive binary completion by induction on the second input dimension. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n} {c : ℝ}

def Completes (T : Tensor m n) (c : ℝ) : Prop :=
  ∃ k, ∃ D : Tensor k n,
    ∀ x y, ‖T (x ⊗ₜ[ℝ] y)‖^2 + ‖D (x ⊗ₜ[ℝ] y)‖^2=c*‖x‖^2*‖y‖^2

theorem completes_mono {a : ℝ} (h : Completes T a) (ha : a≤c) : Completes T c := by
  obtain ⟨k,D,hd⟩ := h
  let B : Domain n →L[ℝ] Domain n :=
    Real.sqrt (c-a) • ContinuousLinearMap.id ℝ (Domain n)
  refine ⟨_,stack D B,fun x y => ?_⟩
  have he : ‖B (x ⊗ₜ[ℝ] y)‖^2=(c-a)*‖x‖^2*‖y‖^2 := by
    change ‖Real.sqrt (c-a) • (x ⊗ₜ[ℝ] y)‖^2=_
    rw [norm_smul,TensorProduct.norm_tmul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr ha),mul_assoc]
  rw [stack_sq,he,←add_assoc,hd]
  ring

theorem completion_step (T : Tensor m (n+1))
    (ih : ∀ {r} (A : Tensor r n) {c : ℝ}, ProductBound A c → Completes A c) :
    Completes T ((spectral T)^2) := by
  obtain ⟨u,v,h⟩ := exists_contact (Nat.succ_pos n) T
  obtain ⟨b,hb⟩ := basis_at (finrank_vec 2) 0 h.1
  rw [←hb] at h
  obtain ⟨i,p,hip⟩ := split_axis h.2.1
  let U := augmented T b v
  have hU : ProductBound (pullRight U i.toLinearMap) ((spectral T)^2) := by
    intro x y
    rw [pullRight_apply]
    exact (augmented_bound h x (i y)).trans_eq (by rw [LinearIsometry.norm_map])
  obtain ⟨k,D,hd⟩ := ih _ hU
  refine ⟨_,stack (extraRow T b v) (pullRight D p),fun x y => ?_⟩
  have hp := hd x (p y)
  rw [pullRight_apply] at hp
  change ‖U (x ⊗ₜ[ℝ] i (p y))‖^2 + _ = _ at hp
  rw [← i.norm_map (p y),hip] at hp
  have hg := augmented_reduce h x y
  rw [stack_sq,pullRight_apply,← add_assoc,←stack_sq]
  change ‖U (x ⊗ₜ[ℝ] y)‖^2+_ = _
  change _ - ‖U (x ⊗ₜ[ℝ] (y-⟪v,y⟫ • v))‖^2 = _ - ‖U (x ⊗ₜ[ℝ] y)‖^2 at hg
  linarith only [hp,hg]

theorem binary_completion (T : Tensor m n) (h : ProductBound T c) : Completes T c := by
  induction n generalizing m c with
  | zero =>
    refine ⟨m,0,fun x y => ?_⟩
    have hy : y=0 := Subsingleton.elim _ _
    simp [hy]
  | succ n ih =>
    refine completes_mono (completion_step T (fun A _ hA => ih A hA)) ?_
    obtain ⟨x,y,hx,hy,he⟩ := exists_contact (Nat.succ_pos n) T
    have hp := h x y
    rwa [hx,hy,one_pow,mul_one,mul_one,he] at hp

theorem feasible_iff_completion (hn : 0<n) : Feasible T ↔ Completes T 1 := by
  constructor
  · intro ht
    apply binary_completion
    intro x y
    have hs := pow_le_pow_left₀ (spectral_nonneg hn T) ht 2
    rw [one_pow] at hs
    exact (slice_bound T x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (sq_nonneg _))
  rintro ⟨_,D,hd⟩
  apply (spectral_le_iff hn T 1).mpr
  intro x hx y hy
  have he := hd x y
  rw [hx,hy,one_pow,mul_one,mul_one] at he
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,←he]
  exact le_add_of_nonneg_right (sq_nonneg _)

end
end StructureCompetition.BinaryMode
