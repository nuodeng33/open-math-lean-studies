import SixthBranchExpressions
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A signed monomial bound for the intermediate constant regime. Five factors are strictly small, and the two projective ratios need only be integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open MF25.ReflectionSixthPacket RatJet Source.Calc
open MultiplicationBudget.BReflection.TransferBase64

structure Index where
  r : ℤ
  w : ℤ
  m : ℤ
  a : ℤ
  b : ℤ
  p : ℤ
  q : ℤ

namespace Index
def nil : Index := ⟨0,0,0,0,0,0,0⟩
def add (x y : Index) : Index :=
  ⟨x.r+y.r,x.w+y.w,x.m+y.m,x.a+y.a,x.b+y.b,x.p+y.p,x.q+y.q⟩
def minus (x y : Index) : Index :=
  ⟨x.r-y.r,x.w-y.w,x.m-y.m,x.a-y.a,x.b-y.b,x.p-y.p,x.q-y.q⟩
def scale (x : Index) (n : ℕ) : Index :=
  ⟨x.r*n,x.w*n,x.m*n,x.a*n,x.b*n,x.p*n,x.q*n⟩

def below (x : Index) := decide (0≤x.r ∧ 0≤x.w ∧ 0≤x.m ∧ 0≤x.a ∧ 0≤x.b ∧
    0≤x.p ∧ 0≤x.q ∧ (0<x.r ∨ 0<x.w ∨ 0<x.m ∨ 0<x.a ∨ 0<x.b))

end Index

structure Frame (Γ : Type) [LinearOrderedCommGroupWithZero Γ] where
  r : Γ
  w : Γ
  m : Γ
  a : Γ
  b : Γ
  p : Γ
  q : Γ
  hr : 0<r
  hw : 0<w
  hm : 0<m
  ha : 0<a
  hb : 0<b
  hp : 0<p
  hq : 0<q
  sr : r<1
  sw : w<1
  sm : m<1
  sa : a<1
  sb : b<1
  sp : p≤1
  sq : q≤1

namespace Frame
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (F : Frame Γ)
def cost (x : Index) :=
  F.r^x.r*F.w^x.w*F.m^x.m*F.a^x.a*F.b^x.b*F.p^x.p*F.q^x.q

theorem positive (x : Index) : 0<F.cost x :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (zpow_pos F.hr _) (zpow_pos F.hw _))
    (zpow_pos F.hm _)) (zpow_pos F.ha _)) (zpow_pos F.hb _)) (zpow_pos F.hp _)) (zpow_pos F.hq _)

theorem base : F.cost Index.nil=1 := by simp [cost,Index.nil]

theorem join (x y : Index) : F.cost (x.add y)=F.cost x*F.cost y := by
  simp only [cost,Index.add,zpow_add₀ F.hr.ne',zpow_add₀ F.hw.ne',zpow_add₀ F.hm.ne',
    zpow_add₀ F.ha.ne',zpow_add₀ F.hb.ne',zpow_add₀ F.hp.ne',zpow_add₀ F.hq.ne']
  ac_rfl

theorem cut (x y : Index) : F.cost (x.minus y)=F.cost x/F.cost y := by
  rw [eq_div_iff (F.positive _).ne',←F.join]
  simp [Index.add,Index.minus]

theorem multiple (x : Index) (n : ℕ) : F.cost (x.scale n)=F.cost x^n := by
  induction n with
  | zero =>
    rw [show x.scale 0=Index.nil by simp [Index.scale,Index.nil],F.base,pow_zero]
  | succ n h =>
    have t : x.scale (n+1)=(x.scale n).add x := by
      simp [Index.scale,Index.add,mul_add]
    rw [t,F.join,h,pow_succ]

theorem strict {x : Index} (h : x.below=true) : F.cost x<1 := by
  rw [Index.below,decide_eq_true_eq] at h
  obtain ⟨r,w,m,a,b,p,q,j⟩ := h
  have r0 := zpow_le_one₀ F.hr F.sr.le r
  have w0 := zpow_le_one₀ F.hw F.sw.le w
  have m0 := zpow_le_one₀ F.hm F.sm.le m
  have a0 := zpow_le_one₀ F.ha F.sa.le a
  have b0 := zpow_le_one₀ F.hb F.sb.le b
  have p0 := zpow_le_one₀ F.hp F.sp p
  have q0 := zpow_le_one₀ F.hq F.sq q
  have d : F.r^x.r*F.w^x.w*F.m^x.m*F.a^x.a*F.b^x.b<1 := by
    rcases j with v|v|v|v|v
    · exact (((mul_le_of_le_one_right zero_le b0).trans
        (mul_le_of_le_one_right zero_le a0)).trans
        ((mul_le_of_le_one_right zero_le m0).trans
          (mul_le_of_le_one_right zero_le w0))).trans_lt (zpow_lt_one₀ F.hr F.sr v)
    · exact (((mul_le_of_le_one_right zero_le b0).trans
        (mul_le_of_le_one_right zero_le a0)).trans
        ((mul_le_of_le_one_right zero_le m0).trans
          (mul_le_of_le_one_left zero_le r0))).trans_lt (zpow_lt_one₀ F.hw F.sw v)
    · exact (((mul_le_of_le_one_right zero_le b0).trans
        (mul_le_of_le_one_right zero_le a0)).trans
        (mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le r0).trans w0))).trans_lt
        (zpow_lt_one₀ F.hm F.sm v)
    · exact ((mul_le_of_le_one_right zero_le b0).trans
        (mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le
          ((mul_le_of_le_one_left zero_le r0).trans w0)).trans m0))).trans_lt
        (zpow_lt_one₀ F.ha F.sa v)
    exact (mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le
      ((mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le r0).trans w0)).trans m0)).trans a0)).trans_lt
      (zpow_lt_one₀ F.hb F.sb v)
  exact ((mul_le_of_le_one_right zero_le q0).trans (mul_le_of_le_one_right zero_le p0)).trans_lt d

#print axioms positive
#print axioms base
#print axioms join
#print axioms cut
#print axioms multiple
#print axioms strict
end Frame
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Transfer strict monomial bounds to an entire sparse list. The extra rays are invoked only when their costs have been bounded independently. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open MF25.ReflectionSixthPacket RatJet Source Source.Calc
open MultiplicationBudget.BReflection.TransferBase64

def project (w : ℕ → Index) : ℕ → ℕ → ℕ → Index
  | 0,_,_ => Index.nil
  | k+1,i,m =>
    if m=0 then Index.nil else if m%64=0 then project w k (i+1) (m/64)
    else ((w i).scale (m%64)).add (project w k (i+1) (m/64))

structure Criterion where
  letters : ℕ → Index
  routes : List (ℕ × Index)

namespace Criterion

def tiny (d : Criterion) (scale : Index) (m : ℕ) : Bool :=
  let x := (project d.letters 43 0 m).add scale
  x.below || d.routes.any (fun j => ((x.scale j.1).minus j.2).below)

def all (d : Criterion) (scale : Index) (p : RP) :=
  p.all (fun a => d.tiny scale a.1)

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {d : Criterion} {F : Frame Γ} {v : Valuation K Γ} {z : ℕ → K}

structure Fits (F : Frame Γ) (v : Valuation K Γ) (z : ℕ → K) (d : Criterion) : Prop where
  allowed : ∀ j ∈ d.routes, F.cost j.2≤1
  letters : ∀ i, v (z i)≤F.cost (d.letters i)

namespace Fits
variable (k : Fits F v z d)
include k

theorem monomial : ∀ n i m : ℕ,
    v (evalMKey z n i m)≤F.cost (project d.letters n i m)
  | 0,_,_ => by rw [evalMKey,project,map_one,F.base]
  | n+1,i,m => by
    by_cases h : m=0
    · subst m
      rw [evalMKey_zero,project,ite_eq_left rfl,F.base,map_one]
    rw [evalMKey,project,ite_eq_right h,map_mul,map_pow]
    split
    · rename_i e
      rw [e,pow_zero,one_mul]
      exact monomial n (i+1) (m/64)
    rw [F.join,F.multiple]
    exact mul_le_mul (pow_le_pow_left₀ zero_le (k.letters i) _) (monomial n (i+1) (m/64)) zero_le zero_le

theorem tight {scale : Index} {m : ℕ} (h : d.tiny scale m=true) :
    v (evalMKey z 43 0 m)*F.cost scale<1 := by
  let x := (project d.letters 43 0 m).add scale
  have q : F.cost x<1 := by
    rw [tiny,Bool.or_eq_true] at h
    rcases h with j|j
    · exact F.strict j
    obtain ⟨b,t,w⟩ := List.any_eq_true.mp j
    have r : F.cost ((x.scale b.1).minus b.2)<1 := F.strict w
    rw [F.cut,F.multiple,div_lt_one₀ (F.positive _)] at r
    exact lt_of_not_ge (fun e => (one_le_pow₀ (n:=b.1) e).not_gt (r.trans_le (k.allowed b t)))
  unfold x at q
  rw [F.join] at q
  exact (mul_le_mul_of_nonneg_right (k.monomial _ _ _) zero_le).trans_lt q

variable [Algebra ℚ K]
theorem remainder (rat : ∀ c : ℚ, v (algebraMap ℚ K c)≤1) (s : Index) (a : K)
    (u : v a≤F.cost s) : ∀ p, d.all s p=true → v (a*Calc.value z p)<1
  | [],_ => by
    change v (a*0)<1
    rw [mul_zero,map_zero]
    exact zero_lt_one
  | (m,c)::p,h => by
    rw [all,List.all_cons,Bool.and_eq_true] at h
    rw [Calc.value,evalR,mul_add]
    apply v.map_add_lt _ (remainder rat s a u p h.2)
    rw [map_mul,map_mul,mul_comm]
    exact (mul_le_mul (mul_le_of_le_one_left zero_le (rat c)) u zero_le zero_le).trans_lt
      (k.tight h.1)

#print axioms monomial
#print axioms tight
#print axioms remainder
end Fits
end Criterion
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
