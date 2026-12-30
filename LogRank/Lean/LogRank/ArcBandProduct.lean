module

public import LogRank.ArcBandTriangle
public import LogRank.ArcBandChange

/-! Compress the product separately at each spectral cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d j m N : ℕ}

def bandMix (v : Coef Z d) (N j : ℕ) : Bi Z d :=
  G v N j * link Z d * kronecker (G v N j) (G v N j)

theorem G_square (v : Coef Z d) (N j : ℕ) :
    PairBand.Ortho (kronecker (G v N j) (G v N j)) := by
  refine ⟨?_,?_⟩
  · change kronecker (G v N j)ᵀ (G v N j)ᵀ = _
    rw [G_symm]
  rw [Matrix.kronecker,← Matrix.mul_kronecker_mul,G_sq]

theorem bandMix_cost (v : Coef Z d) (N j : ℕ) : Cost (bandMix v N j) (4^2) := by
  have hu : Moment.Contractive (1 : Op Z d) := by
    intro x
    simp [Moment.test]
  have h : Cost (link Z d) 8 := by
    simpa only [Arc.link,Matrix.mul_one] using Sobolev.blend_bound hu
  exact (cost_sandwich (G_ortho v N j) (G_square v N j) (by norm_num) h).weaken (by norm_num)

theorem bandMix_left (v : Coef Z d) (N : ℕ) (h : j ≤ m) :
    G v N m * bandMix v N j = bandMix v N j := by
  rw [bandMix,← Matrix.mul_assoc,← Matrix.mul_assoc,G_nested v N h]

theorem bandMix_right (v : Coef Z d) (N : ℕ) (h : j ≤ m) :
    bandMix v N j * kronecker (G v N m) (G v N m) = bandMix v N j := by
  rw [bandMix,Matrix.mul_assoc _ (kronecker _ _),Matrix.kronecker,
    ← Matrix.mul_kronecker_mul,G_nested' v N h]

theorem bandMix_support (v : Coef Z d) (N j : ℕ) :
    G v N j * bandMix v N j =
      G v N j * bandMix v N j * kronecker (G v N j) (G v N j) := by
  rw [Matrix.mul_assoc,bandMix_right v N le_rfl]

theorem bandMix_cancel (v : Coef Z d) (N j : ℕ) :
    G v N j * (link Z d - bandMix v N j) * kronecker (G v N j) (G v N j) = 0 := by
  rw [Matrix.mul_sub,Matrix.sub_mul,bandMix_left v N le_rfl,
    bandMix_right v N le_rfl]
  exact sub_self _

end LogRank.Square.Fast.Arc
