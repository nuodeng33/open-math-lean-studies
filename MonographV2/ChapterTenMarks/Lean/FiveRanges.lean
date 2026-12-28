import FiveData
import FiveRoots
namespace Perturbed.Five
open Perturbed.Interval Perturbed.Bridge Chapter10.SevenMarkRationalCertificate
def polyBall (L : List ℚ) (x : Ball) := L.foldr (fun a s => (Ball.point a).add (x.mul s)) (Ball.point 0)
noncomputable def polyR (L : List ℚ) (x : ℝ) := L.foldr (fun (a:ℚ) (s:ℝ) => (a:ℝ)+x*s) 0
theorem poly_ok (L : List ℚ) {x : Ball} {z : ℝ} (h : x.holds z) : (polyBall L x).holds (polyR L z) := by
  induction L with
  | nil => simpa [polyBall,polyR] using Ball.point_ok 0
  | cons a L ih => exact Ball.add_ok (Ball.point_ok _) (Ball.mul_ok h ih)
def dCoeff : List ℚ := [0, 8/5, 12/5, 14/5, 1]
def jCoeff : List ℚ := [39999999766207/125000000000000, 79999999503451/125000000000000, 9679999993340033/1500000000000000, 459999999802933/75000000000000, 11/6]
def aCoeff (k : ℕ) (j : Fin 5) : List ℚ := [entry A k j,entry A (k+1) j,entry A (k+2) j]
def weakBox (i : Fin 7) (j : Fin 5) : Ball :=
 ((polyBall dCoeff (rootBox i)).mul (polyBall (aCoeff 0 j) (rootBox i))).sub
 ((polyBall jCoeff (rootBox i)).mul (polyBall (aCoeff 3 j) (rootBox i)))
noncomputable def weakReal (z : ℝ) (j : Fin 5) : ℝ := den z * polyR (aCoeff 0 j) z - J z * polyR (aCoeff 3 j) z
theorem dIdentity (x:ℝ) : polyR dCoeff x = den x := by
  norm_num [polyR,dCoeff,den,StructureCompetition.SevenMarks.Example.p,StructureCompetition.SevenMarks.Example.A];ring
theorem jIdentity (x:ℝ) : polyR jCoeff x = J x := by
  norm_num [polyR,jCoeff,J,StructureCompetition.SevenMarks.Example.p,StructureCompetition.SevenMarks.Example.C₀,StructureCompetition.SevenMarks.Example.Δ,StructureCompetition.SevenMarks.Example.E₀,StructureCompetition.SevenMarks.Example.A,StructureCompetition.SevenMarks.Example.change];ring
theorem weak_ok {i : Fin 7} (j : Fin 5) {z : ℝ} (h : (rootBox i).holds z) :
    (weakBox i j).holds (weakReal z j) := by
  unfold weakReal
  rw [← dIdentity,← jIdentity]
  exact Ball.sub_ok (Ball.mul_ok (poly_ok _ h) (poly_ok _ h)) (Ball.mul_ok (poly_ok _ h) (poly_ok _ h))
def wCenters : List (List ℤ) := [[894181787366537044196455353159615904539847, 573738954014693458412327483929103925477094, -59929578899936821720260432311089850520, 40652081766392952650568118081137426940, 21157182886461849858685703491922700285], [550482567896732390341804246058135165463, 371824518400702680736244766011705833361, -90518059314551625985334732711751284, 196327105053835088560542350674206598, 168888927374641458625286055980354389], [419017160648274154571868218762656158621, 278646418947118833959842722928755958119, -67694279464512473603172017789088955, 144632682218494995768760209797019721, 125481620117555343572199704230518294], [93955079448007124346626003607620169707, 57341594785763672784503081315724591745, -15065126859097039109039648439604514, 31530492644597898434862889412037797, 28256498669349063679391986125296872], [57607051750106844728989765618932698064, 34050627242264942018466977802642702865, -9363750854749420883155494561028838, 19732432605647641880728183792447921, 17742996886900714721454357446750705], [-33522212251049921645162287980373382767, -51683209505207912878754024937081867865, 4767704308757671139754809171614211, -16082296550076785841636280461980908, 453154352600140979327189204808622], [-270929163433282801453160306650781053698, -264153058963291931721225443269877263977, 26883002916087137276937197266885603, -58957549008892046714502036889623709, -7262117157452302525236787078715486]]
def wBox (i : Fin 7) (j : Fin 5) : Ball :=
 ⟨(((wCenters.getD i.val []).getD j.val 0 : ℤ):ℚ)/(10^35),2/(10^35)⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem w_inside (i : Fin 7) (j : Fin 5) : (weakBox i j).inside (wBox i j) := by
  fin_cases i <;> revert j <;> decide +kernel
theorem w_ok {i : Fin 7} (j : Fin 5) {z : ℝ} (h : (rootBox i).holds z) : (wBox i j).holds (weakReal z j) :=
  Ball.enlarge (weak_ok j h) (w_inside i j)
end Perturbed.Five
