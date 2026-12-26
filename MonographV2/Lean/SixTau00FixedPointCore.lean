import SixTau00FixedPointValuation
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 200000

attribute [local irreducible] sixTauOps sixTauEnds sixTau00Rows sixTau00Centers sixTau00Braw sixTau00InputModel sixTau00InputReal sixTau00Radius sixTau00Bden

def sixTau00RadReal (i:Fin 12):ℝ:=sixTau00PairReal (sixTau00Radius.getD i.val (0,1))

theorem sixTau00RadReal_pos (i:Fin 12):0<sixTau00RadReal i:=by
  unfold sixTau00RadReal sixTau00PairReal
  exact div_pos (by exact_mod_cast (sixTau00Radius_pos i).1)
    (by exact_mod_cast (sixTau00Radius_pos i).2)

def sixTau00Step (p:Fin 26→ℝ) (w:Fin 12→ℝ) (i:Fin 12):ℝ:=
  w i-(sixTau00Breal.mulVec (sixTau00RootVec p w)) i/sixTau00RadReal i

theorem normalized_step_continuous {m:ℕ} (B:Matrix (Fin m) (Fin m) ℝ)
    (r:Fin m→ℝ) (f:(Fin m→ℝ)→Fin m→ℝ)
    (hf:∀ j,Continuous (fun w=>f w j)):
    Continuous (fun w i=>w i-(B.mulVec (f w)) i/r i) := by
  apply continuous_pi
  intro i
  change Continuous (fun w:Fin m→ℝ=>w i-(∑ j:Fin m,B i j*f w j)/r i)
  exact (continuous_apply i).sub ((continuous_finsetSum Finset.univ
    (f:=fun j w=>B i j*f w j) fun j _=>
    continuous_const.mul (hf j)).div_const _)

theorem sixTau00Step_continuous (p:Fin 26→ℝ):Continuous (sixTau00Step p):=by
  unfold sixTau00Step
  exact normalized_step_continuous sixTau00Breal sixTau00RadReal
    (sixTau00RootVec p) (sixTau00RootVec_continuous p)

theorem sixTauEnds_getD (i:Fin 12):
    sixTauEnds[i.val]! = sixTauEnds.getD i.val 0 :=
  Array.getElem!_eq_getD (xs:=sixTauEnds) (i:=i.val)

#print axioms sixTau00_row_matrix
#print axioms sixTau00Step_continuous
end
end ChapterSixVolume
