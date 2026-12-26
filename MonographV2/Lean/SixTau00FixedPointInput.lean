import SixTauGraphContinuous
import JointBoxResidual
import SixTau00InputSound
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

attribute [local irreducible] sixTau00Rows sixTau00Centers sixTau00InputModel

def sixTauJoin (p:Fin 26→ℝ) (w:Fin 12→ℝ):Fin 38→ℝ:=pack p w

theorem sixTauJoin_left (p:Fin 26→ℝ) (w:Fin 12→ℝ) (i:Fin 26):
    sixTauJoin p w (Fin.castAdd 12 i)=p i:=
  congrFun (left_pack p w) i

theorem sixTauJoin_right' (p:Fin 26→ℝ) (w:Fin 12→ℝ) (i:Fin 12):
    sixTauJoin p w (Fin.natAdd 26 i)=w i:=
  congrFun (right_pack p w) i

theorem sixTauJoin_bound (p:Fin 26→ℝ) (w:Fin 12→ℝ)
    (hp:∀ j,|p j|≤1) (hw:∀ j,|w j|≤1):
    ∀ j,|sixTauJoin p w j|≤1:=by
  intro j
  refine @Fin.addCases 26 12 (fun j=>|sixTauJoin p w j|≤1) ?_ ?_ j
  · intro i; rw [sixTauJoin_left]; exact hp i
  · intro i; rw [sixTauJoin_right']; exact hw i

theorem sixTauJoin_right (p:Fin 26→ℝ) (w:Fin 12→ℝ) (i:Fin 12):
    sixTauJoin p w ⟨26+i.val,by omega⟩=w i:=
  sixTauJoin_right' p w i

theorem sixTauJoin_continuous (p:Fin 26→ℝ) (j:Fin 38):
    Continuous (fun w:Fin 12→ℝ=>sixTauJoin p w j):=by
  refine @Fin.addCases 26 12 (fun j=>Continuous (fun w:Fin 12→ℝ=>sixTauJoin p w j)) ?_ ?_ j
  · intro i
    simpa only [sixTauJoin_left] using (continuous_const:Continuous (fun _ :Fin 12→ℝ=>p i))
  · intro i
    simpa only [sixTauJoin_right'] using (continuous_apply i:Continuous (fun w:Fin 12→ℝ=>w i))

theorem sixTau00Input_continuous (p:Fin 26→ℝ) (i:ℕ):
    Continuous (fun w:Fin 12→ℝ=>sixTau00InputReal (sixTauJoin p w) i):=by
  by_cases hi:i<38
  · simp only [sixTau00InputReal,dite_eq_left hi]
    let m:=sixTau00InputModel ⟨i,hi⟩
    have he : Continuous (fun w:Fin 12→ℝ=>m.c+∑ j:Fin 38,m.a j*sixTauJoin p w j) :=
      continuous_const.add (continuous_finsetSum Finset.univ
        (f:=fun j w=>m.a j*sixTauJoin p w j) fun j _=>
        continuous_const.mul (sixTauJoin_continuous p j))
    simpa only [TaylorModel.linear,m] using he
  · simp only [sixTau00InputReal,dite_eq_right hi]
    exact continuous_const


#print axioms sixTau00Input_continuous
end
end ChapterSixVolume
