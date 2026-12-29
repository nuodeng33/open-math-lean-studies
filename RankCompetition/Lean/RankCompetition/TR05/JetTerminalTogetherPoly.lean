module

public import RankCompetition.TR05.JetTerminalTest
public import RankCompetition.TR05.JetCircuitGeneric

/-!
Polynomial dependence of every generating column in a terminal trial,
including the sums of coefficients in both coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

open Circuit RankCompetition.TR05.Group

namespace Sections

variable {I A B : Type} {N : ℕ}

theorem left (i : I) (p : ℕ) (x : A) :
    IsPoly (fun z : I → Seed A B => dx (z i) p x) :=
  IsPoly.linear (⟨⟨fun z => dx (z i) p x, fun u v => by simp [dx]⟩,
    fun c u => by simp [dx]⟩ : (I → Seed A B) →ₗ[ℝ] ℝ)

theorem right (i : I) (q : ℕ) (y : B) :
    IsPoly (fun z : I → Seed A B => dy (z i) q y) :=
  IsPoly.linear (⟨⟨fun z => dy (z i) q y, fun u v => by simp [dy]⟩,
    fun c u => by simp [dy]⟩ : (I → Seed A B) →ₗ[ℝ] ℝ)

theorem sum_left (i : I) (p : ℕ) (x : A) :
    IsPoly (fun z : I → Seed A B => upto (dx (z i)) p x) := by
  simp only [upto, before, Finset.sum_apply]
  exact IsPoly.sum _ (z:=fun j (z : I → Seed A B) => dx (z i) j x) (fun j _ => left _ _ _)

theorem sum_right (i : I) (q : ℕ) (y : B) :
    IsPoly (fun z : I → Seed A B => upto (dy (z i)) q y) := by
  simp only [upto, before, Finset.sum_apply]
  exact IsPoly.sum _ (z:=fun j (z : I → Seed A B) => dy (z i) j y) (fun j _ => right _ _ _)

theorem ticket [Fintype A] (i : I) (p : ℕ) (q : Fin N) :
    PMap (fun z : I → Seed A B => stamp (z i) p q) :=
  poly_pi (fun v => (sum_left (B:=B) i p v.1).mul (.const (basisPoint q v.2)))

variable [Fintype A] [Fintype B]

theorem raw (i : I) (p q : ℕ) :
    PMap (fun z : I → Seed A B => rawCell (z i) p q) :=
  Layout.play (left i p) (right i q)

theorem main (i : I) (p q : ℕ) :
    PMap (fun z : I → Seed A B => mainCell (z i) p q) :=
  Layout.play (sum_left i p) (sum_right i q)

theorem final (i : I) (p q : ℕ) :
    PMap (fun z : I → Seed A B => lastCell (z i) p q) := by
  induction p generalizing q with
  | zero => exact raw i _ _
  | succ p ih =>
    cases q with
    | zero => exact raw i _ _
    | succ q => exact PMap.add (raw i _ _) (ih q)

theorem joined (i : I) (p : ℕ) (q : Fin N) :
    PMap (fun z : I → Seed A B => pair (z i) p q) :=
  PMap.prod (ticket i p q) (final i p q.val)

theorem radial (i : I) (p : ℕ) :
    PMap (fun z : I → Seed A B => line (z i) p) := by
  simp_rw [convolution]
  exact PMap.sum _ (z:=fun l (z : I → Seed A B) => outer (dx (z i) l) (dy (z i) (p-l)))
    (fun l _ => Layout.play (left (B:=B) i l) (right (A:=A) i (p-l)))

end Sections

end RankCompetition.TR05.Jet.Terminal
