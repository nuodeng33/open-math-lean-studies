import DyadicGraphRunSound
import SixTau00InputData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def sixTau00PairReal (a:ℤ×ℤ):ℝ := (a.1:ℝ)/(a.2:ℝ)

def sixTau00InputModel (i:Fin 38) : TaylorModel (Fin 38) (Fin sixTauK) :=
  ⟨sixTau00PairReal (sixTau00Centers.getD i.val (0,1)),
    fun j=>sixTau00PairReal ((sixTau00Rows.getD i.val #[]).getD j.val (0,1)),
    fun _ _=>0,fun _=>0⟩

def sixTau00InputReal (v:Fin 38→ℝ) (i:ℕ):ℝ :=
  if h:i<38 then (sixTau00InputModel ⟨i,h⟩).c+(sixTau00InputModel ⟨i,h⟩).linear v else 0

theorem sixTau00InputDenoms :
    (∀ i:Fin 38,0<(sixTau00Centers.getD i.val (0,1)).2) ∧
    (∀ i j:Fin 38,0<((sixTau00Rows.getD i.val #[]).getD j.val (0,1)).2) := by
  decide +kernel

/-- Generic affine-input soundness. The kernel does not unfold the large
literal calibration arrays while proving the zero quadratic/tail terms. -/
theorem affineFrozenInput_sound (S:ℤ) {n K:ℕ} (c:ℤ×ℤ) (a:Fin n→ℤ×ℤ)
    (hc:0<c.2) (ha:∀ j,0<(a j).2):
    ((⟨DyadicIvl.ofFrac S c.1 c.2,
      Array.ofFn (fun j=>DyadicIvl.ofFrac S (a j).1 (a j).2),
      Array.replicate n (Array.replicate n ⟨0,0⟩),Array.replicate K ⟨0,0⟩⟩:FrozenDyadicJet).thaw n K).Sound S
      (⟨sixTau00PairReal c,fun j=>sixTau00PairReal (a j),fun _ _=>0,fun _=>0⟩:TaylorModel (Fin n) (Fin K)) := by
  refine ⟨DyadicIvl.ofFrac_holds hc,?_,?_,?_⟩
  · intro j
    change ((Array.ofFn (fun j:Fin n=>DyadicIvl.ofFrac S (a j).1 (a j).2)).getD j.val ⟨0,0⟩).Holds S _
    rw [array_getD_ofFn_fin]
    exact DyadicIvl.ofFrac_holds (ha j)
  · intro j k
    simp [FrozenDyadicJet.thaw,DyadicIvl.Holds,Array.getD_eq_getD_getElem?]
  · intro j
    simp [FrozenDyadicJet.thaw,DyadicIvl.Holds,Array.getD_eq_getD_getElem?]

theorem sixTau00Input_sound (i:Fin 38) :
    ((sixTau00Input i).thaw 38 sixTauK).Sound sixTau00S (sixTau00InputModel i) := by
  exact affineFrozenInput_sound sixTau00S
    (sixTau00Centers.getD i.val (0,1))
    (fun j=>((sixTau00Rows.getD i.val #[]).getD j.val (0,1)))
    (sixTau00InputDenoms.1 i) (sixTau00InputDenoms.2 i)

theorem sixTau00_graph_inputs (v:Fin 38→ℝ) :
    GraphInputs (K:=sixTauK) sixTau00S v (sixTau00InputReal v) sixTau00Inputs := by
  intro i a hi
  obtain ⟨hil,he⟩:=Array.getElem?_eq_some_iff.mp hi
  have hh:i<38:=by simpa only [sixTau00Inputs,Array.size_ofFn] using hil
  have ha:sixTau00Input ⟨i,hh⟩=a:=by simpa only [sixTau00Inputs,Array.getElem_ofFn] using he
  rw [←ha]
  refine ⟨sixTau00InputModel ⟨i,hh⟩,sixTau00Input_sound _,?_⟩
  intro u
  simp only [sixTau00InputReal,dite_eq_left,hh,TaylorModel.eval,TaylorModel.quadratic,TaylorModel.tails,sixTau00InputModel]
  simp

#print axioms sixTau00InputDenoms
#print axioms sixTau00_graph_inputs
end
end ChapterSixVolume
