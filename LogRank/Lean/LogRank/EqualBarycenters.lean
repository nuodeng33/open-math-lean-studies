module

public import LogRank.UniformSaddle

/-! The potential can ignore every difference between priors
that induces no difference in the vector of expected answers.
This permits recombination at equal barycenters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    {F : Matrix A B ℝ} {w : I → ℝ}

open Matrix
variable {a₀ : A → Vec F.rank} {b₀ : B → Vec F.rank}

omit [Fintype A] in
theorem full_injective (D : Matrix A (Fin n) ℝ) (h : n ≤ D.rank) :
    Function.Injective D.mulVec := by
  have he := D.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,Module.finrank_pi,Fintype.card_fin] at he
  have hh : Module.finrank ℝ D.mulVecLin.ker = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hh)

omit [Fintype A] in
theorem detects (W : Matrix A B ℝ) (u : A → Vec W.rank) (v : B → Vec W.rank)
    (h : ∀ x y, dot (u x) (v y) = W x y) :
    Function.Injective (fun z => fun y => dot z (v y)) := by
  let D := Matrix.of v
  have he : W = (Matrix.of u) * Dᵀ := Matrix.ext fun x y => (h x y).symm
  have hr : W.rank ≤ D.rank := (congrArg Matrix.rank he).le.trans
    ((rank_mul_le_right _ _).trans_eq (rank_transpose _))
  intro z z' hv
  apply full_injective D hr
  funext y
  have hh := congrFun hv y
  simpa [D,dot,mulVec,dotProduct,mul_comm] using hh

theorem row_same (he : ∀ x y, dot (a₀ x) (b₀ y) = F x y) {p p' : A → ℝ}
    (h : ∀ y, avg p (fun x => F x y) = avg p' (fun x => F x y)) :
    center p a₀ = center p' a₀ := by
  apply detects F a₀ b₀ he
  funext y
  simpa only [dot_center,he] using h y

omit [Fintype A] in
theorem col_same (he : ∀ x y, dot (a₀ x) (b₀ y) = F x y) {q q' : B → ℝ}
    (h : ∀ x, avg q (F x) = avg q' (F x)) :
    center q b₀ = center q' b₀ := by
  let D := Matrix.of a₀
  have hf : F = D * (Matrix.of b₀)ᵀ := Matrix.ext fun x y => (he x y).symm
  have hr : F.rank ≤ D.rank := (congrArg Matrix.rank hf).le.trans (rank_mul_le_left _ _)
  apply full_injective D hr
  ext x
  change dot (a₀ x) (center q b₀) = dot (a₀ x) (center q' b₀)
  simp only [dot_center_right,he]
  exact h x

def Invariant (F : Matrix A B ℝ) (T : Potential A B) :=
  ∀ p q p' q', (∀ y, avg p (fun x => F x y) = avg p' (fun x => F x y)) →
    (∀ x, avg q (F x) = avg q' (F x)) → T p q = T p' q'

theorem controls (hf : ∀ x y, |F x y| ≤ 1) :
    ∃ T, Controls F (16*scale F.rank) T ∧ Invariant F T := by
  obtain ⟨a,b,ha,hb,he⟩ := factor hf
  refine ⟨compactValue a b,factor_controls hf ha hb he,fun p q p' q' hu hv => ?_⟩
  rw [compactValue,compactValue,row_same he hu,col_same he hv]

end LogRank.Saddle
