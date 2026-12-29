module

public import RankCompetition.TR05.JetChart

/-!
The differential of each length-one or length-two term belongs to the original confluence columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Confluence

variable {K Q : Type} [Fintype K] (H : Chart K Q)

abbrev Aug (K : Type) := Option K → ℝ

def singleWeight (x u : Aug K) : Tang K := (u none,x none • restOf u)

def dualWeight (x y u v : Aug K) : Duo K :=
  ((v none,y none • restOf u + u none • restOf y + x none • restOf v),
    0,x none • restOf u)

theorem first_path {k : ℕ} (h : k = 1) (x u : Fin k → Aug K)
    (q : Q) (i : Fin k) :
    HasDerivAt (fun s : ℝ =>
      (item (radialMask H q) (x+s • u)).coeff (k-1))
      (tangent H (restOf (x i)) (singleWeight (x i) (u i)) q) 0 := by
  subst k
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp_rw [show 1-1 = (0:ℕ) from rfl,one_value]
  have hd := (Chart.line (x 0 none) (u 0 none)).fun_mul
    (H.val_line (restOf (x 0)) (restOf (u 0)) q)
  simpa only [singleWeight,tangent_apply,map_smul,zero_smul,zero_mul,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,add_zero] using! hd

theorem second_path {k : ℕ} (h : k = 2) (x u : Fin k → Aug K)
    (q : Q) (i j : Fin k) (hi : i.val = 0) (hj : j.val = 1) :
    HasDerivAt (fun s : ℝ =>
      (item (radialMask H q) (x+s • u)).coeff (k-1))
      (doublet H (restOf (x i),restOf (x j))
        (dualWeight (x i) (x j) (u i) (u j)) q) 0 := by
  subst k
  have hi' : i = 0 := Fin.ext hi
  have hj' : j = 1 := Fin.ext hj
  subst i j
  simp_rw [show 2-1 = (1:ℕ) from rfl,two_value]
  have hd := ((Chart.line (x 1 none) (u 1 none)).fun_mul
    (H.val_line (restOf (x 0)) (restOf (u 0)) q)).fun_add
    ((Chart.line (x 0 none) (u 0 none)).fun_mul
      (H.der_line (restOf (x 0)) (restOf (x 1)) (restOf (u 0)) (restOf (u 1)) q))
  have hr : H.hess (restOf (x 0)) (restOf (x 1)) ((x 0 none) • restOf (u 0)) q =
      x 0 none * H.hess (restOf (x 0)) (restOf (x 1)) (restOf (u 0)) q :=
    congrFun ((polar H _ _).map_smul _ _) q
  simp only [zero_mul,zero_smul,add_zero] at hd
  rw [doublet_apply,tangent_apply]
  simp only [dualWeight,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr]
  convert hd using 1
  · rfl
  · ring

end RankCompetition.TR05.Jet
