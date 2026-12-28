module

public import LogRank.ScaledTransition

/-! Exact transfers of sign differences. The coefficient map need only be contractive. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


structure Recoding (z : X → Z → ℝ) (z' : X → V → ℝ) (d : ℕ) where
  op : Matrix (Key V d) (Key Z d) ℝ
  energy : ∀ f, en (op *ᵥ f) ≤ en f
  commutes : ∀ c, opᵀ * damp V d c = damp Z d c * opᵀ
  at_zero : ∀ f, (op *ᵥ f) (empty V d) = f (empty Z d)
  degree : ∀ {k f}, DegreeLE f k → DegreeLE (op *ᵥ f) k
  eval : ∀ x i f, Jet.eval (z' i - z' x) ⬝ᵥ (op *ᵥ f) =
    Jet.eval (z i - z x) ⬝ᵥ f
  quad : ∀ f (a : ℝ), op *ᵥ (concat f f + a • f) =
    concat (op *ᵥ f) (op *ᵥ f) + a • (op *ᵥ f)
  restrict : ∀ {L : Type} [Fintype L] (H : Matrix (Key V d) L ℝ) (x : X),
    Moment.Contractive H → (∀ i, H.col i ∈ positive z' x) →
    Moment.Contractive (opᵀ * H) ∧ Angle.mass (opᵀ * H) ≤ Angle.mass H ∧
      ∀ i, (opᵀ * H).col i ∈ positive z x
  read : ∀ {L : Type} (H : Matrix (Key V d) L ℝ) f s,
    Square.read (opᵀ * H) f s = Square.read H (op *ᵥ f) s

def Recoding.refl (z : X → Z → ℝ) (d : ℕ) : Recoding z z d where
  op := 1
  energy := by simp
  commutes := by simp
  at_zero := by simp
  degree := by simp
  eval := by simp
  quad := by simp
  restrict := by
    intro L _ H x hh hm
    rw [transpose_one,Matrix.one_mul]
    exact ⟨hh,le_rfl,hm⟩
  read := by simp

def Recoding.chain (e : Recoding z z' d) (e' : Recoding z' z'' d) :
    Recoding z z'' d where
  op := e'.op * e.op
  energy := by intro f; rw [← mulVec_mulVec]; exact (e'.energy _).trans (e.energy _)
  commutes := by
    intro c
    rw [transpose_mul,Matrix.mul_assoc,e'.commutes,← Matrix.mul_assoc,e.commutes,Matrix.mul_assoc]
  at_zero := by intro f; rw [← mulVec_mulVec,e'.at_zero,e.at_zero]
  degree := by intro k f hf; rw [← mulVec_mulVec]; exact e'.degree (e.degree hf)
  eval := by intro x i f; rw [← mulVec_mulVec,e'.eval,e.eval]
  quad := by intro f a; rw [← mulVec_mulVec,e.quad,e'.quad,← mulVec_mulVec]
  restrict := by
    intro L _ H x hh hm
    obtain ⟨hc,hp,he⟩ := e'.restrict H x hh hm
    obtain ⟨hu,hv,hw⟩ := e.restrict _ x hc he
    rw [transpose_mul,Matrix.mul_assoc]
    exact ⟨hu,hv.trans hp,hw⟩
  read := by
    intro L H f s
    rw [transpose_mul,Matrix.mul_assoc,e.read,e'.read,← mulVec_mulVec]

omit [Fintype I] in
theorem mul_damped (c : ℝ) (P : Matrix I (Key Z d) ℝ) (i : I) (u : Key Z d) :
    (P * damp Z d c) i u = P i u * (c^u.val.length)⁻¹ := by
  change (P * damp Z d c)ᵀ u i = _
  rw [transpose_mul,damp_symm,damp_mul,transpose_apply,mul_comm]

def Recoding.single (z : X → Z → ℝ) (R : X → Square.Op Z d) (S : ℝ) :
    Recoding z (widen z R S) d where
  op := J Z d
  energy := fun f => (Square.J_en f).le
  commutes := by
    intro c
    ext u v
    rw [damp_mul,mul_damped,transpose_apply]
    by_cases hv : v = old u
    · subst v
      rw [Square.old_length,mul_comm]
    simp [J,hv]
  at_zero := Square.J_empty
  degree := by intro _ _ h; exact Square.J_degree h
  eval := Square.J_value z R S
  quad := Square.J_quadratic
  restrict := fun H x hc hh => Square.restrict_probe z R S x H hc hh
  read := fun H f s => funext (Square.read_old H f s)

end LogRank.Rounds
