module
public import Ch6Upper.Plane56Thin
public import Hist56.WordExclusions
public import Hist56.OpenPath25
public import Hist56.Words1

@[expose] public section

/-! The two coefficient sets at budget eight, before closure. Nonemptiness
uses an actual regular sample, and scaling changes only the final readout. -/
namespace Ch6Upper.Plane56.ThinError
open Polynomial StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection
open MF25.ChapterSix MF25.ChapterSix.RealHistory MF25.ChapterSix.UpperComplete
open Set Metric MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

lemma make_scale {d : ℕ} (a : ℝ) (x : VectorAt d) :
    make (a • x) = a • make x := by
  rw [make,make,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Polynomial.smul_eq_C_mul]

theorem full_stable : stable full56 := by
  rintro a x ha ⟨hn,V,hg,hp⟩
  refine ⟨?_,V,hg,?_⟩
  · rw [make_scale,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    exact mul_ne_zero ha.ne' hn
  · rw [make_scale]
    exact V.smul_mem a hp

theorem words_stable (S : Finset GateWord) : stable (wordUnion56 S) := by
  rintro a x ha ⟨l,hl,hn,V,hg,hp⟩
  refine ⟨l,hl,?_,V,hg,?_⟩
  · rw [make_scale,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    exact mul_ne_zero ha.ne' hn
  · rw [make_scale]
    exact V.smul_mem a hp

theorem listed_nonempty : (wordUnion56 listed32).Nonempty := by
  have hw : OpenRanks.Path25.valid 0 := mem_of_mem_nhds OpenRanks.Path25.valid_near
  obtain ⟨a,b,c,d,e,f,g,h,hd⟩ := hw
  let p := HistoryJets.Path25.output (OpenRanks.Path25.param 0)
  change p.natDegree = 56 at hd
  have hn : p ≠ 0 := by intro eq; rw [eq,natDegree_zero] at hd; contradiction
  have lead : p.coeff 56 ≠ 0 := by rw [←hd]; exact leadingCoeff_ne_zero.mpr hn
  have step := HistoryJets.Path25.exact_gate_history _ a b c d e f g h
  have row : word56 HistoryJets.Path25.strictWord (fun i => p.coeff i.val) := by
    unfold word56
    have me : make (fun i : Fin 57 => p.coeff i.val) = p := make_inv (by omega : p.natDegree < 57)
    rw [me]
    exact ⟨lead,step⟩
  exact ⟨_,HistoryJets.Path25.strictWord,by decide +kernel,row⟩

def allError := peak (completed full56)
def listedError := peak (completed (wordUnion56 listed32))

theorem listed_bound (x : AvoidEucl 57) :
    infDist x (completed (wordUnion56 listed32)) ≤ ‖x‖ * listedError := by
  obtain ⟨_,_,_,h⟩ := peak_attained (completed (wordUnion56 listed32))
  exact avoid_cone_bound _ (origin listed_nonempty (words_stable _))
    (stable_closed (words_stable _)) isClosed_closure _ h x

theorem full_bound (x : AvoidEucl 57) :
    infDist x (completed full56) ≤ ‖x‖ * allError := by
  obtain ⟨_,_,_,h⟩ := peak_attained (completed full56)
  exact avoid_cone_bound _ (origin (listed_nonempty.mono listed32_subset_full) full_stable)
    (stable_closed full_stable) isClosed_closure _ h x

#print axioms listed_nonempty
#print axioms words_stable
#print axioms full_stable
#print axioms listed_bound
#print axioms full_bound
end
end Ch6Upper.Plane56.ThinError
