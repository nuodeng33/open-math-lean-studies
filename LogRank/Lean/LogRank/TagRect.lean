module

public import LogRank.LiftSchedule

/-! A rectangular positive probe can be replaced by a square one at every order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Matrix Jet Square Compression
open scoped Classical

theorem contr_closed (I J : Type) [Fintype I] [Fintype J] :
    IsClosed {H : I → J → ℝ | Moment.Contractive (Matrix.of H)} := by
  unfold Moment.Contractive
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro v
  have h : Continuous (fun H : I → J → ℝ => Matrix.of H *ᵥ v) :=
    continuous_pi fun i => (continuous_apply i).dotProduct continuous_const
  exact isClosed_le (h.dotProduct h) continuous_const

private theorem rect_dot_step {Z J : Type} [Fintype Z] [Fintype J] {d : ℕ}
    (H : Matrix (Key Z d) J ℝ) (q p : Key Z d → ℝ) (t : ℕ) :
    Square.read H q (t+1) ⬝ᵥ Square.read H p (t+1) =
      ∑ a, ∑ b, (H * Hᵀ) a b *
        (Square.read H (slice q a) t ⬝ᵥ Square.read H (slice p b) t) := by
  let f (u : Key Z d → ℝ) (y : Tape J t) (a : Key Z d) :=
    Square.read H (slice u a) t y
  rw [dotProduct, Match.sum_cons, sum_comm]
  calc
    _ = ∑ y, f q y ⬝ᵥ ((H * Hᵀ) *ᵥ f p y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← mulVec_mulVec, Compression.adjoint, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      rw [read_step, read_step]
      rfl
    _ = _ := by
      simp only [f, mulVec, dotProduct, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

private theorem rect_dot_gram {Z J K : Type} [Fintype Z] [Fintype J] [Fintype K]
    {d : ℕ} (H : Matrix (Key Z d) J ℝ) (G : Matrix (Key Z d) K ℝ)
    (he : H * Hᵀ = G * Gᵀ) (q p : Key Z d → ℝ) (t : ℕ) :
    Square.read H q t ⬝ᵥ Square.read H p t = Square.read G q t ⬝ᵥ Square.read G p t := by
  induction t generalizing q p with
  | zero => simp only [dotProduct, Fintype.sum_unique, read_nil]
  | succ t ih =>
    rw [rect_dot_step, rect_dot_step, he]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      congrArg (_ * ·) (ih (slice q a) (slice p b))

theorem square_probe {X Z J : Type} [Fintype Z] [Fintype J] {d : ℕ}
    {z : X → Z → ℝ} {x : X} (H : Matrix (Jet.Key Z d) J ℝ)
    (hc : Moment.Contractive H) (hp : ∀ i, H.col i ∈ Jet.positive z x) :
    ∃ G : Square.Op Z d, Moment.Contractive G ∧ Angle.mass G = Angle.mass H ∧ (∀ i, G.col i ∈ Jet.positive z x) ∧
      ∀ (q : Jet.Key Z d → ℝ) (t : ℕ),
        Compression.en (Square.read H q t) = Compression.en (Square.read G q t) := by
  obtain ⟨A, hA, hAA⟩ := Angle.root_exists (A := H * Hᵀ) (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose H)
  let G : Square.Op Z d := Jet.F z x * A
  have hf := Square.positive_fixed z x H hp
  have hg : G * Gᵀ = H * Hᵀ := by
    unfold G
    rw [transpose_mul, Angle.sym hA, ← Matrix.mul_assoc, Matrix.mul_assoc _ A A, hAA,
      ← Matrix.mul_assoc (Jet.F z x) H, hf, Matrix.mul_assoc, ← transpose_mul, hf]
  have hgt : Moment.Contractive Gᵀ := by
    intro v
    rw [Moment.test_cov, transpose_transpose, hg]
    simpa only [Moment.test_cov, transpose_transpose] using hc.trans v
  refine ⟨G, ?_, by rw [Angle.mass,hg]; rfl, ?_, fun q t => rect_dot_gram H G hg.symm q q t⟩
  · simpa only [transpose_transpose] using hgt.trans
  intro i
  rw [← Jet.F_range z x]
  exact ⟨A.col i, rfl⟩

end LogRank.NilTest
