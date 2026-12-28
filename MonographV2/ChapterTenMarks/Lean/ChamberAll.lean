import NormCert0
import NormCert1
import NormCert2
import NormCert3
import NormCert4
import NormCert5
import NormCert6
import NormCert7
import NormCert8
import NormCert9
import NormCert10
import NormCert11
import NormCert12
import NormCert13
import NormCert14
import NormCert15
import NormCert16
import NormCert17
import NormCert18
import NormCert19
import NormCert20
import NormCert21
import NormCert22
import NormCert23
import NormCert24
import NormCert25
import NormCert26
import NormCert27
import NormCert28
import NormCert29
import NormCert30
import NormCert31
import NormCert32
import NormCert33
import NormCert34
import ChamberLift
import ChamberCounts
namespace Perturbed.Chamber
open Perturbed.Interval Perturbed.Five
theorem whole (a b c:Fin 35) : a<b → b<c → eligible a b c → test a b c := by
  fin_cases a
  · exact cert0 b c
  · exact cert1 b c
  · exact cert2 b c
  · exact cert3 b c
  · exact cert4 b c
  · exact cert5 b c
  · exact cert6 b c
  · exact cert7 b c
  · exact cert8 b c
  · exact cert9 b c
  · exact cert10 b c
  · exact cert11 b c
  · exact cert12 b c
  · exact cert13 b c
  · exact cert14 b c
  · exact cert15 b c
  · exact cert16 b c
  · exact cert17 b c
  · exact cert18 b c
  · exact cert19 b c
  · exact cert20 b c
  · exact cert21 b c
  · exact cert22 b c
  · exact cert23 b c
  · exact cert24 b c
  · exact cert25 b c
  · exact cert26 b c
  · exact cert27 b c
  · exact cert28 b c
  · exact cert29 b c
  · exact cert30 b c
  · exact cert31 b c
  · exact cert32 b c
  · exact cert33 b c
  · exact cert34 b c

theorem normals_three (f:Fin 7→ℝ) (hf:∀ i,(rootBox i).holds (f i))
    (a b c:Fin 35) (hab:a<b) (hbc:b<c) (he:eligible a b c) :
    LinearIndependent ℝ ![normal f a,normal f b,normal f c] := by
  have hh : (three a b c).box.holds (det3 (normal f a) (normal f b) (normal f c)) := by
    unfold three
    rw [ZBall.bminor]
    exact minor_ok (normal_ok f hf a) (normal_ok f hf b) (normal_ok f hf c)
  have nz := ZBall.excludes_zero hh (of_decide_eq_true (whole a b c hab hbc he))
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![normal f a,normal f b,normal f c]
  have eq : M.det = det3 (normal f a) (normal f b) (normal f c) := by
    rw [Matrix.det_fin_three]
    simp [M,det3]
    ring
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A:=M) (eq ▸ nz)
end Perturbed.Chamber
namespace Chapter10.WeakJacobian.Paper.Pert
open Perturbed.Interval Perturbed.Five Perturbed.Chamber StructureCompetition.SevenMarks
noncomputable section
theorem real_projected_595_6405 : ∃ (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ), StrictMono f ∧
 (∀ i, Example.R true (f i)=0) ∧ (∀ i,StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) ∧
 (∀ i, AnalyticAt ℝ (u i) baseR) ∧
 (∀ a b : Fin 35, a<b → LinearIndependent ℝ ![projectedNormal u a,projectedNormal u b]) ∧
 (∀ a b c : Fin 35, a<b → b<c → eligible a b c →
      LinearIndependent ℝ ![projectedNormal u a,projectedNormal u b,projectedNormal u c]) := by
  obtain ⟨f,fm,fr,fb⟩ := exist_all_roots
  choose u ha hb using fun i => real_root_branch (f i) (fr i)
  refine ⟨f,u,fm,fr,hb,ha,actual_pair_normals f u fr fb ha (fun i => (hb i).start),?_⟩
  intro a b c hab hbc he
  have eq (g : Fin 35 → Fin 3 → ℝ) : (fun i : Fin 3 => g (![a,b,c] i)) = ![g a,g b,g c] := by
    funext i;fin_cases i <;> rfl
  rw [← eq]
  apply lifted_normals f u fr ha (fun i => (hb i).start)
  rw [eq]
  exact normals_three f fb a b c hab hbc he
#print axioms real_projected_595_6405
#print axioms chamber_census
end
end Chapter10.WeakJacobian.Paper.Pert
