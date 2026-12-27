import SixPhysicalRecovery
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section

def H7 (Z U : P) (h v w : ℝ) : P := Z^4+h•Z^3+v•(U*Z^2)+w•(U*Z)
def T7 (Z U : P) (h v w d e b j k : ℝ) : P :=
  Z^6+(h+d)•Z^5+(v+e)•(U*Z^4)+(w+h*e+v*d)•(U*Z^3)+b•Z^3+j•(U*Z^2)+k•(U*Z)
def H7left (Z U : P) (h v w : ℝ) : P :=
  Z^2+((h+1)/2)•Z+(((h+1)/2)*v-w)•U
def H7right (Z U : P) (h v w : ℝ) : P :=
  Z^2+((h-1)/2)•Z+(w-((h-1)/2)*v)•U

theorem H7_extra (Z U : P) (h v w : ℝ) :
    H7left Z U h v w * H7right Z U h v w =
    H7 Z U h v w + (((h+1)/2)*((h-1)/2))•Z^2 +
      ((((h+1)/2)*v-w)*(w-((h-1)/2)*v))•U^2 := by
  let a : ℝ := (h+1)/2
  let d : ℝ := (h-1)/2
  have ha : C a + C d = C h := by rw [←map_add]; congr 1; dsimp [a,d]; ring
  have hd : C a-C d = (1:P) := by
    rw [←map_sub]
    have hh : a-d=1 := by dsimp [a,d]; ring
    rw [hh,map_one]
  change (Z^2+a•Z+(a*v-w)•U)*(Z^2+d•Z+(w-d*v)•U)=
    H7 Z U h v w+(a*d)•Z^2+((a*v-w)*(w-d*v))•U^2
  unfold H7
  simp only [smul_eq_C_mul,map_mul,map_sub]
  linear_combination (Z^3)*(ha) + (U*Z^2*C v+U*Z*C w)*hd

def b07 (b tau v e d h : ℝ) := b-tau*v*e+d*h^2
def j07 (j w d h v : ℝ) := j-w*d+d*h*v
def g7 (h v w d e : ℝ) := w-h*e-v*d+2*d*e
def lam7 (b j k tau h v w d e : ℝ) :=
  (e*b07 b tau v e d h + d*j07 j w d h v -d*h*w-k)/g7 h v w d e

def Ho7 (Z U : P) (h v w d e b0 j0 lam : ℝ) : P :=
  H7 Z U h v w+lam•Z^2+(b0+(h-d)*lam)•Z+(j0+(v-e)*lam)•U

/-- Exact fourth gate residual expansion after substitution of U²=tau Z+rho.
The three residual coefficients are precisely the original b0, j0 and lambda equations. -/
theorem T7_expanded (Z U : P) (tau rho h v w d e b j k b0 j0 lam : ℝ)
    (hu : U^2=tau•Z+rho•(1:P)) :
    Ho7 Z U h v w d e b0 j0 lam * Lpoly Z U d e =
      T7 Z U h v w d e b j k+(d*h+lam)•H7 Z U h v w+
      (b0-b-d*h^2+e*tau*v)•Z^3+
      (j0-j-d*h*v+d*w)•(U*Z^2)+
      (e*b0+d*j0-d*h*w-k-g7 h v w d e*lam)•(U*Z)+
      (b0*d-d^2*lam+d*h*lam+e*rho*v+e*tau*w)•Z^2+
      (e*(-e*lam*tau+j0*tau+lam*tau*v+rho*w))•Z+
      (e*rho*(-e*lam+j0+lam*v))•(1:P) := by
  have he : Ho7 Z U h v w d e b0 j0 lam * Lpoly Z U d e -
    (T7 Z U h v w d e b j k+(d*h+lam)•H7 Z U h v w+
      (b0-b-d*h^2+e*tau*v)•Z^3+
      (j0-j-d*h*v+d*w)•(U*Z^2)+
      (e*b0+d*j0-d*h*w-k-g7 h v w d e*lam)•(U*Z)+
      (b0*d-d^2*lam+d*h*lam+e*rho*v+e*tau*w)•Z^2+
      (e*(-e*lam*tau+j0*tau+lam*tau*v+rho*w))•Z+
      (e*rho*(-e*lam+j0+lam*v))•(1:P)) =
    ((e*v)•Z^2+(e*w)•Z+(e*(j0+(v-e)*lam))•(1:P)) *
      (U^2-(tau•Z+rho•(1:P))) := by
    unfold Ho7 Lpoly T7 H7 g7
    simp only [smul_eq_C_mul,map_mul,map_add,map_sub,map_pow,map_neg,map_ofNat]
    ring
  rw [hu,sub_self,mul_zero] at he
  exact sub_eq_zero.mp he

theorem T7_modulo (Z U : P) (tau rho h v w d e b j k : ℝ)
    (hu : U^2=tau•Z+rho•(1:P)) (hg : g7 h v w d e≠0) :
    Ho7 Z U h v w d e (b07 b tau v e d h) (j07 j w d h v)
        (lam7 b j k tau h v w d e) * Lpoly Z U d e -
      (T7 Z U h v w d e b j k+(d*h+lam7 b j k tau h v w d e)•H7 Z U h v w)
      ∈ freeSpan Z U := by
  rw [T7_expanded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu]
  have hb : b07 b tau v e d h-b-d*h^2+e*tau*v=0 := by unfold b07; ring
  have hj : j07 j w d h v-j-d*h*v+d*w=0 := by unfold j07; ring
  have hl : e*b07 b tau v e d h+d*j07 j w d h v-d*h*w-k-
      g7 h v w d e*lam7 b j k tau h v w d e=0 := by
    unfold lam7
    field_simp
    ring
  rw [hb,hj,hl,zero_smul,zero_smul,zero_smul,add_zero,add_zero,add_zero]
  rw [show ∀ a b c d : P, a+b+c+d-a=b+c+d from by intros; abel]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (freeZ2 _ _))
    (Submodule.smul_mem _ _ (freeZ _ _))) (Submodule.smul_mem _ _ (free1 _ _))

/-- The two signed products encode A and B exactly (including arbitrary
N,K), with real readout because the actual guard kappa>0. -/
def sevenProd (M N R K : P) (r : ℝ) : P :=
  (M+N+r•(R+K))*(M-N+r•(R-K))
def sevenA (M N R K : P) (kap : ℝ) : P := M^2-N^2+kap•(R^2-K^2)
def sevenB (M N R K : P) : P := M*R-N*K

theorem sevenProd_identity (M N R K : P) (r : ℝ) :
    sevenProd M N R K r = sevenA M N R K (r^2)+(2*r)•sevenB M N R K := by
  unfold sevenProd sevenA sevenB
  simp only [smul_eq_C_mul,map_mul,map_pow,map_ofNat]
  ring

theorem sevenProd_readout (M N R K : P) (kap : ℝ) (hk : 0<kap)
    (S : Space ℝ) (hplus : sevenProd M N R K (Real.sqrt kap)∈S)
    (hminus : sevenProd M N R K (-Real.sqrt kap)∈S) :
    sevenA M N R K kap∈S ∧ sevenB M N R K∈S := by
  rw [sevenProd_identity,Real.sq_sqrt hk.le] at hplus
  rw [sevenProd_identity,neg_sq,Real.sq_sqrt hk.le] at hminus
  let r:=Real.sqrt kap
  let A:=sevenA M N R K kap
  let B:=sevenB M N R K
  have hh1 : A+(2*r)•B∈S:=hplus
  have hh2 : A+(2*(-r))•B∈S:=hminus
  have ha := S.smul_mem (1/2:ℝ) (S.add_mem hh1 hh2)
  have hb := S.smul_mem ((4*r)⁻¹) (S.sub_mem hh1 hh2)
  have ha' : (1/2:ℝ) • (A+(2*r)•B+(A+(2*(-r))•B)) = A := by
    module
  have hb' : (4*r)⁻¹ • (A+(2*r)•B-(A+(2*(-r))•B))=B := by
    have hr : r≠0 := (Real.sqrt_pos.2 hk).ne'
    have he : A+(2*r)•B-(A+(2*(-r))•B)=(4*r)•B := by module
    rw [he,smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num : (4:ℝ)≠0) hr),one_smul]
  rw [ha'] at ha
  rw [hb'] at hb
  exact ⟨ha,hb⟩

#print axioms T7_modulo
#print axioms sevenProd_readout
end
end ChapterSixVolume
