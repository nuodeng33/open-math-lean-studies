module
public import Ch6Upper.Plane56Head
public import JetWords.LowTargets

@[expose] public section

/-! Recover the two active coefficients and the three free rows by readout, with the exact
   normalization used at the two centers of Proposition 6.12. -/

namespace Ch6Upper.Plane56
open Polynomial MultiplicationBudget Ch6Upper.BoxInverse Ch6Upper.Eight55
open JetWords.LowPlane
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def target (x : Block) : VecN 55 := fun i =>
  if h : 6 ≤ i.val then x ⟨54-i.val,by omega⟩
  else if i.val = 3 then 1 else 0

def center : VecN 55 := target 0

theorem target_high (p : ℝ[X]) (n : ℕ) (a : 6 ≤ n) (b : n < 55) :
    target (higher p) ⟨n,b⟩ = p.coeff n := by
  simp only [target, higher, dite_eq_left a]
  congr 1
  omega

def bottom (p : ℝ[X]) := C (p.coeff 2) * X^2 + C (p.coeff 1) * X + C (p.coeff 0)

def liftLow (z : VecN 55) (p : ℝ[X]) : VecN 55 := fun i =>
  if i.val = 52 then z 52 + p.coeff 2 else if i.val = 53 then z 53 + p.coeff 1
  else if i.val = 54 then z 54 + p.coeff 0 else z i

theorem free_readout (z : VecN 55) (p : ℝ[X]) (a b : ℝ) :
    adjusted (liftLow z p) a b = adjusted z a b + bottom p := by
  change F z * G z + rLin [z 47,z 48,z 49,z 50,z 51,
      z 52+p.coeff 2,z 53+p.coeff 1,z 54+p.coeff 0] (W z) +
      C a * L z + C b * Q z = _
  simp only [adjusted,output,W,rLin,rLinAux,bottom,map_add]
  ring

theorem solve_readout {p : ℝ[X]} {z : VecN 55} (hp : Centered p)
    (hz : chart z = target (higher p))
    (eq : p.coeff 3 = 1 + z 0 * p.coeff 4 + z 1 * p.coeff 5) :
    adjusted (liftLow z p) (p.coeff 5) (p.coeff 4) = p := by
  rw [free_readout]
  obtain ⟨hod,ho56,ho55⟩ := output_head z
  obtain ⟨hpd,hp56,hp55⟩ := hp
  ext n
  have h : (output z).coeff n +
      p.coeff 5 * ((X^5 + C (z 1) * X^3 : ℝ[X]).coeff n) +
      p.coeff 4 * ((X^4 + C (z 0) * X^3 : ℝ[X]).coeff n) =
      (adjusted z (p.coeff 5) (p.coeff 4)).coeff n := by
    simp only [adjusted,L,Q,Qpoly,Rpoly,coeff_add,coeff_C_mul]
  rw [coeff_add,← h]
  by_cases a : 6 ≤ n
  · have top : (output z).coeff n = p.coeff n := by
      by_cases b : n < 55
      · exact (congrFun hz ⟨n,b⟩).trans (target_high p n a b)
      by_cases e : 55 = n
      · rw [← e,ho55,hp55]
      by_cases f : 56 = n
      · rw [← f,ho56,hp56]
      rw [coeff_eq_zero_of_natDegree_lt (hod.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (hpd.trans_lt (by omega))]
    simp [bottom,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X,top,
      show n ≠ 5 by omega,show n ≠ 4 by omega,show n ≠ 3 by omega,
      show n ≠ 2 by omega,show n ≠ 1 by omega,show n ≠ 0 by omega]
  · have hlow : (output z).coeff n = if n = 3 then 1 else 0 := by
      have l : n < 55 := by omega
      have hx := congrFun hz ⟨n,l⟩
      simpa only [chart,target,dite_eq_right a] using hx
    rw [hlow]
    interval_cases n <;> norm_num [bottom,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X]
    rw [eq]
    ring

def Solves (s : Block → VecN 55) : Prop :=
  ∀ y : Block, (∀ i, |y i| ≤ radius) → 0 < s y 31 ∧ chart (s y) = target y

theorem local_of_chart {s : Block → VecN 55} (sol : Solves s) :
    localReadout (fun y => s y 0) (fun y => s y 1) := by
  intro p hp hy relation
  obtain ⟨hk,hz⟩ := sol (higher p) hy
  have hg : 0 < liftLow (s (higher p)) p 31 := hk
  have ht := eight_products _ hg (p.coeff 5) (p.coeff 4)
  rw [solve_readout hp hz relation] at ht
  exact ht

theorem pair_of_charts {s r : Block → VecN 55} (hs : Solves s) (hr : Solves r)
    (hp : Positive (fun y => s y 0) (fun y => s y 1))
    (hn : Negative (fun y => r y 0) (fun y => r y 1)) :
    LocalPair (fun y => s y 0) (fun y => s y 1) (fun y => r y 0) (fun y => r y 1) :=
  ⟨hp,hn,local_of_chart hs,local_of_chart hr⟩

#print axioms free_readout
#print axioms solve_readout
#print axioms local_of_chart
#print axioms pair_of_charts
end
end Ch6Upper.Plane56
