module

public import RankCompetition.TR05.JetDuoTogether
public import RankCompetition.TR05.JetCircuitMotions

/-!
The linear displacement distinguishes the second block. Quadratic displacements route both internal variations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

namespace Data
variable (D : Data I) (z : Key I → Seed A B)

def route (t : ℝ) (i : Key I) : I → ℝ[X] := Pi.single i.1 1 +
    (if i.2 then Pi.single (D.f i.1) (C t) else 0) + Pi.single (D.dest i) (C (t^2)*X)

def mid (i : Key I) (v : Grid A B) : I → Grid A B :=
  if i.2 then Pi.single (D.f i.1) v else 0

def patch (i : Key I) (t : ℝ) (v w : Grid A B) : I → Grid A B :=
  Pi.single i.1 v + t • D.mid i v + t^2 • (Pi.single (D.dest i) w : I → Grid A B)

theorem route_coeff (t : ℝ) (i : Key I) (j : I) (g : ℝ[X]) (k : ℕ) :
    (D.route t i j * g).coeff k =
      ((if j=i.1 then g.coeff k else 0) +
       t * (if i.2 then if j=D.f i.1 then g.coeff k else 0 else 0)) +
      if j=D.dest i then t^2 * (if k=0 then 0 else g.coeff (k-1)) else 0 := by
  have he : (X*g).coeff k = if k=0 then 0 else g.coeff (k-1) := by cases k <;> simp
  simp only [route,Pi.add_apply,Pi.single_apply,add_mul,coeff_add]
  congr 1
  · congr 1
    · split <;> simp
    split <;> simp only [Pi.single_apply,Pi.zero_apply,zero_mul,coeff_zero,mul_zero]
    split <;> simp
  split <;> simp only [mul_assoc,coeff_C_mul,zero_mul,coeff_zero,he]

theorem sent_x (t : ℝ) (i : Key I) (u : A → ℝ) (k : ℕ) :
    columnX u (z i).1.2 (D.route t i) k =
      D.patch i t (outer u (dy (z i) k)) (Layout.lag (fun l => outer u (dy (z i) l)) k) := by
  funext j p
  simp only [columnX,route_coeff,patch,mid,Pi.add_apply,Pi.single_apply,Pi.smul_apply,
    smul_eq_mul,Layout.lag]
  split_ifs <;> simp [outer,dy,Pi.single_apply] <;> (try split_ifs) <;> (try simp [outer,dy]) <;> ring

theorem sent_y (t : ℝ) (i : Key I) (v : B → ℝ) (k : ℕ) :
    columnY v (z i).1.1 (D.route t i) k =
      D.patch i t (outer (dx (z i) k) v) (Layout.lag (fun l => outer (dx (z i) l) v) k) := by
  funext j p
  simp only [columnY,route_coeff,patch,mid,Pi.add_apply,Pi.single_apply,Pi.smul_apply,
    smul_eq_mul,Layout.lag]
  split_ifs <;> simp [outer,dx,Pi.single_apply] <;> (try split_ifs) <;> (try simp [outer,dx]) <;> ring

end Data

end Duo

end RankCompetition.TR05.Jet
