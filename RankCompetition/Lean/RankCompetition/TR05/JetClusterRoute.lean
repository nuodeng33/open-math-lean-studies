module

public import RankCompetition.TR05.JetClusterData

/-!
Distinct linear coefficients and separate quadratic shifts for clusters with a common source.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Plan
variable (D : Plan I T) (e : T → ℝ)

def send (t : ℝ) (i : T) : I → ℝ[X] := Pi.single (D.src i) 1 +
    Pi.single (D.f (D.src i)) (C (t*e i)) + Pi.single (D.finalRow i) (C (t^2)*X)

def mid (i : T) (v : Grid A B) : I → Grid A B :=
  e i • (Pi.single (D.f (D.src i)) v : I → Grid A B)

def patch (i : T) (t : ℝ) (v w : Grid A B) : I → Grid A B :=
  Pi.single (D.src i) v + t • D.mid e i v + t^2 • (Pi.single (D.finalRow i) w : I → Grid A B)

theorem coeff (t : ℝ) (i : T) (j : I) (g : ℝ[X]) (k : ℕ) :
    (D.send e t i j * g).coeff k =
      ((if j=D.src i then g.coeff k else 0) +
       t*e i*(if j=D.f (D.src i) then g.coeff k else 0)) +
      if j=D.finalRow i then t^2 * (if k=0 then 0 else g.coeff (k-1)) else 0 := by
  have he : (X*g).coeff k = if k=0 then 0 else g.coeff (k-1) := by cases k <;> simp
  simp only [send,Pi.add_apply,Pi.single_apply,add_mul,coeff_add]
  congr 1
  · congr 1
    · split <;> simp
    split <;> simp only [coeff_C_mul,zero_mul,mul_zero,coeff_zero]
  split <;> simp only [mul_assoc,coeff_C_mul,zero_mul,coeff_zero,he]

variable (z : T → Seed A B)
theorem sent_x (t : ℝ) (i : T) (u : A → ℝ) (k : ℕ) :
    columnX u (z i).1.2 (D.send e t i) k =
      D.patch e i t (outer u (dy (z i) k)) (Layout.lag (fun l => outer u (dy (z i) l)) k) := by
  funext j p
  simp only [columnX,coeff,patch,mid,Pi.add_apply,Pi.single_apply,Pi.smul_apply,
    smul_eq_mul,Layout.lag]
  split_ifs <;> simp [outer,dy] <;> ring

theorem sent_y (t : ℝ) (i : T) (v : B → ℝ) (k : ℕ) :
    columnY v (z i).1.1 (D.send e t i) k =
      D.patch e i t (outer (dx (z i) k) v) (Layout.lag (fun l => outer (dx (z i) l) v) k) := by
  funext j p
  simp only [columnY,coeff,patch,mid,Pi.add_apply,Pi.single_apply,Pi.smul_apply,
    smul_eq_mul,Layout.lag]
  split_ifs <;> simp [outer,dx] <;> ring

end Plan

end Cluster

end RankCompetition.TR05.Jet
