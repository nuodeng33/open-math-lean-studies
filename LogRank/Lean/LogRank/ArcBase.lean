module

public import LogRank.SobolevChange
public import LogRank.SobolevInverse

/-! Quadratic change of the positive slot and joint tests of its first two orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {G H J P : Op Z d} {B : Bi Z d}


abbrev Branch (Z : Type) (d : ℕ) := Key Z d ⊕ Duo Z d

def stem (Z : Type) [Fintype Z] (d : ℕ) : Op Z d :=
  diagonal present * Sobolev.down Z d

def forked (Z : Type) [Fintype Z] (d : ℕ) : Bi Z d :=
  (cut Z d)ᵀ * kronecker (stem Z d) (stem Z d)

def bent (B : Bi Z d) : Op Z d :=
  stem Z d - (1/2:ℝ) • (forked Z d * Bᵀ)

def bundle (Z : Type) [Fintype Z] (d : ℕ) : Matrix (Key Z d) (Branch Z d) ℝ :=
  Matrix.fromCols (stem Z d) (forked Z d)

def joint (G : Op Z d) : Matrix (Branch Z d) (Branch Z d) ℝ :=
  Matrix.fromBlocks G 0 0 (kronecker G G)

def patch (G J : Op Z d) (t : ℝ) := G + t • (J-G)

def dial (G J : Op Z d) (t : ℝ) : Matrix (Branch Z d) (Branch Z d) ℝ :=
  Matrix.fromBlocks (patch G J t) 0 0 (t • kronecker J J)

def link (Z : Type) [Fintype Z] (d : ℕ) : Bi Z d :=
  Sobolev.blend (Sobolev.down Z d)

end LogRank.Square.Fast.Arc
