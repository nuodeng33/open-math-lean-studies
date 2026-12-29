module

public import RankCompetition.TR05.JetCircuitGeneric
public import RankCompetition.TR05.JetRowSize

/-!
Three groups of homogeneous coefficient columns and the quadratic perturbation of the row vector.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

abbrev Bands (I A B : Type) := Submodule ℝ (I → Grid A B)

def columnX (u : A → ℝ) (b : B → ℝ[X]) (y : I → ℝ[X]) (k : ℕ) : I → Grid A B :=
  fun i p => u p.1 * (y i * b p.2).coeff k

def columnY (v : B → ℝ) (a : A → ℝ[X]) (y : I → ℝ[X]) (k : ℕ) : I → Grid A B :=
  fun i p => v p.2 * (y i * a p.1).coeff k

structure Offers (W : Bands I A B) (s : ℕ) (y : I → ℝ[X]) (z : Seed A B) : Prop where
  dir : ∀ i : I, ∀ k < s, Pi.single i (line z k) ∈ W
  left : ∀ u : A → ℝ, ∀ k < s, columnX u z.1.2 y k ∈ W
  right : ∀ v : B → ℝ, ∀ k < s, columnY v z.1.1 y k ∈ W

namespace Layout
variable (L : Layout I) (z : I → Seed A B)

def route (t : ℝ) (i : I) : I → ℝ[X] :=
  Pi.single i 1 + Pi.single (L.target i) (C (t^2)*X)

def extraRoute (t : ℝ) (i : I) : I → ℝ[X] :=
  Pi.single i 1 + Pi.single (L.side i) (C t)

def lastSeed (w : Seed A B) : Seed A B :=
  ((fun a => C (w.2.1 a),fun b => C (w.2.2 b)),0)

structure Sent (W : ℝ → Bands I A B) : Prop where
  send : ∀ t i, Offers (W t) (L.s i) (L.route t i) (z i)
  single : ∀ t i, L.extra i = true → Offers (W t) 1 (L.extraRoute t i) (lastSeed (z i))

def lag (f : ℕ → Grid A B) (k : ℕ) := if k=0 then 0 else f (k-1)

theorem route_coeff (t : ℝ) (i j : I) (g : ℝ[X]) (k : ℕ) :
    (L.route t i j * g).coeff k =
      (if j=i then g.coeff k else 0) +
      if j=L.target i then t^2 * (if k=0 then 0 else g.coeff (k-1)) else 0 := by
  have he : (X*g).coeff k = if k=0 then 0 else g.coeff (k-1) := by
    cases k <;> simp
  simp only [route,Pi.add_apply,Pi.single_apply,add_mul,coeff_add]
  congr 1
  · split <;> simp
  split <;> simp only [mul_assoc,coeff_C_mul,zero_mul,coeff_zero,he]

theorem routed_left (t : ℝ) (i : I) (u : A → ℝ) (k : ℕ) :
    columnX u (z i).1.2 (L.route t i) k =
      Pi.single i (outer u (dy (z i) k)) +
      t^2 • (Pi.single (L.target i) (lag (fun l => outer u (dy (z i) l)) k) : I → Grid A B) := by
  funext j p
  simp only [columnX,route_coeff,Pi.add_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,
    lag]
  split_ifs <;> simp [outer,dy] <;> ring

theorem routed_right (t : ℝ) (i : I) (v : B → ℝ) (k : ℕ) :
    columnY v (z i).1.1 (L.route t i) k =
      Pi.single i (outer (dx (z i) k) v) +
      t^2 • (Pi.single (L.target i) (lag (fun l => outer (dx (z i) l) v) k) : I → Grid A B) := by
  funext j p
  simp only [columnY,route_coeff,Pi.add_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,
    lag]
  split_ifs <;> simp [outer,dx] <;> ring

end Layout

end Circuit

end RankCompetition.TR05.Jet
