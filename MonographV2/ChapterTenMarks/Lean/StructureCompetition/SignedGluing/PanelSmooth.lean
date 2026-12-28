module

public import StructureCompetition.SignedGluing.Panel

/-!
# Local Lipschitz control of the entire quadratic pencil

SIGNED-GLUING.md §3. Apply one smooth inverse to any nearby pair
in the ambient space. The same function gives the moving target rows
and the actual tested rows.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {P : E → Prefix}

theorem SmoothPrefix.product (h : SmoothPrefix x P) {u v : E → Four}
    (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun y => rowsVector (productRows (P y) (readQuad (u y)) (readQuad (v y)))) x := by
  have a := contDiffAt_pi.mp hu
  have b := contDiffAt_pi.mp hv
  exact smooth_six ((a 0).mul (b 0))
    (((a 0).mul (b 2)).add ((b 0).mul (a 2)))
    (((a 0).mul (b 3)).add ((b 0).mul (a 3)))
    ((((a 1).mul (b 2)).add ((b 1).mul (a 2))).sub ((h.u.mul (a 1)).mul (b 1)))
    ((((a 1).mul (b 3)).add ((b 1).mul (a 3))).sub ((h.v.mul (a 1)).mul (b 1)))
    ((((a 2).mul (b 3)).add ((b 2).mul (a 3))).sub ((h.h.mul (a 1)).mul (b 1)))

theorem SmoothPrefix.panel_smooth (h : SmoothPrefix x P) {a b : E → Coords}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    ContDiffAt ℝ 1 (fun y => panel (P y) (a y) (b y)) x := by
  have hp := h.u.prodMk (h.v.prodMk h.h)
  have hi := smooth_combine (h.product ha.fst hb.fst) (smooth_read hb.snd.fst) 2 (-4)
  exact hp.prodMk ((h.test ha).prodMk (hi.prodMk (h.sq hb.fst)))

variable {y : TrialSpace} {L : Retract}

theorem PairWindow.panel_smooth (h : PairWindow y) (hl : IsUnit (compression L (pairBase y))) :
    ContDiffAt ℝ 1 (readPanel L) y :=
  h.smooth.panel_smooth (h.first_smooth hl) (h.second_smooth hl)

theorem PairAt.panel_eq {Q : Prefix} {f g : ℝ[X]} {a b : Coords} (h : PairAt Q f g)
    (hq : Q.h ≠ 0) (hl : IsUnit (compression L Q))
    (hf : f = assembly Q a) (hg : g = frame Q b) : readPanel L (packed f g) = panel Q a b := by
  have he := (h.read hq).2
  have hu : IsUnit (compression L (pairBase (packed f g))) := he.symm ▸ hl
  have ha := read_first (u:=a) hu (by rw [h.fixed.2.1,he,hf])
  have hb := read_second (v:=b) hu (by rw [h.fixed.2.2,he,hg])
  rw [readPanel,ha,hb,he]

end
end StructureCompetition.SignedGluing
