module
public import SecondActualBoundaryRows

/-! With the last two tests discharged, six of the common rows form
a triangular chain. No symmetry or saturation of an ideal is required. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
open MultiplicationBudget.BReflection
noncomputable section
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Common
variable {K : Type} [Field K] [Algebra (ZMod 31) K]

theorem components (cb : Need272) (cr : Need275) (x : ℕ → K) (h : vanishes x) :
    x 0=0 ∧ x 1=0 ∧ x 2=0 ∧ x 3=0 ∧ x 5=0 := by
  have hc : (31:K)=0 := char_eq
  have b := pin272 cb x h
  have r := pin275 cr x h
  have g : x 7=0 := by
    linear_combination 17*row0 x h - 6*x 7*hc
  have d : x 0=0 := by
    have e := row4 x h
    rw [b,g,r] at e
    refine eq_zero_of_pow_eq_zero (show _ ^ (3:ℕ)=0 from ?_)
    linear_combination 3*e - (9+2*x 0^3)*hc
  have z : x 1=0 := by
    have e := row2 x h
    rw [b,g,r,d] at e
    refine eq_zero_of_pow_eq_zero (show _ ^ (3:ℕ)=0 from ?_)
    linear_combination 26*e - (78+135*x 1^3)*hc
  have u : x 3=0 := by
    have e := row1 x h
    rw [d,z] at e
    linear_combination e
  have s : x 5=0 := by
    have e := row6 x h
    rw [b,g,r,d] at e
    refine eq_zero_of_pow_eq_zero (show _ ^ (2:ℕ)=0 from ?_)
    linear_combination 26*e - (130*x 2+187*x 5^2)*hc
  have t : x 2=0 := by
    have e := row5 x h
    rw [d,s] at e
    refine eq_zero_of_pow_eq_zero (show _ ^ (2:ℕ)=0 from ?_)
    linear_combination 30*e - 29*x 2^2*hc
  exact ⟨d,z,t,u,s⟩

#print axioms components

theorem derive273 (cb : Need272) (cr : Need275) : Need273 := by
  intro F _ _ x ha
  have last : orig273=coreRows++[0x800000000004001000000000000001e] := by decide +kernel
  have h : vanishes x := by
    intro u hu
    apply ha
    rw [last,List.mem_append]
    exact .inl hu
  have z : x 0=0 := (components cb cr x h).1
  have e := ha 0x800000000004001000000000000001e (by rw [last];exact List.mem_append_right _ (List.mem_singleton_self _))
  have v : unpackSPoly 2502 0x800000000004001000000000000001e=[(0,30),(35184372088833,1)] := by decide +kernel
  rw [v] at e
  norm_num [evalSPoly,evalMKey,z] at e
  have hc : (31:F)=0 := char_eq
  apply one_ne_zero (α:=F)
  linear_combination hc-e

#print axioms derive273

theorem derive276 (cb : Need272) (cr : Need275) : Need276 := by
  intro F _ _ x ha
  have last : orig276=coreRows++[0x800008000000001000000000000001e] := by decide +kernel
  have h : vanishes x := by
    intro u hu
    apply ha
    rw [last,List.mem_append]
    exact .inl hu
  have z : x 5=0 := (components cb cr x h).2.2.2.2
  have e := ha 0x800008000000001000000000000001e (by rw [last];exact List.mem_append_right _ (List.mem_singleton_self _))
  have v : unpackSPoly 2502 0x800008000000001000000000000001e=[(0,30),(35184405643264,1)] := by decide +kernel
  rw [v] at e
  norm_num [evalSPoly,evalMKey,z] at e
  have hc : (31:F)=0 := char_eq
  apply one_ne_zero (α:=F)
  linear_combination hc-e

#print axioms derive276

theorem derive277 (cb : Need272) (cr : Need275) : Need277 := by
  intro F _ _ x ha
  have last : orig277=coreRows++[0x800000001000001000000000000001e] := by decide +kernel
  have h : vanishes x := by
    intro u hu
    apply ha
    rw [last,List.mem_append]
    exact .inl hu
  have z : x 2=0 := (components cb cr x h).2.2.1
  have e := ha 0x800000001000001000000000000001e (by rw [last];exact List.mem_append_right _ (List.mem_singleton_self _))
  have v : unpackSPoly 2502 0x800000001000001000000000000001e=[(0,30),(35184372089856,1)] := by decide +kernel
  rw [v] at e
  norm_num [evalSPoly,evalMKey,z] at e
  have hc : (31:F)=0 := char_eq
  apply one_ne_zero (α:=F)
  linear_combination hc-e

#print axioms derive277

theorem derive278 (cb : Need272) (cr : Need275) : Need278 := by
  intro F _ _ x ha
  have last : orig278=coreRows++[0x800000020000001000000000000001e] := by decide +kernel
  have h : vanishes x := by
    intro u hu
    apply ha
    rw [last,List.mem_append]
    exact .inl hu
  have z : x 3=0 := (components cb cr x h).2.2.2.1
  have e := ha 0x800000020000001000000000000001e (by rw [last];exact List.mem_append_right _ (List.mem_singleton_self _))
  have v : unpackSPoly 2502 0x800000020000001000000000000001e=[(0,30),(35184372121600,1)] := by decide +kernel
  rw [v] at e
  norm_num [evalSPoly,evalMKey,z] at e
  have hc : (31:F)=0 := char_eq
  apply one_ne_zero (α:=F)
  linear_combination hc-e

#print axioms derive278

theorem derive279 (cb : Need272) (cr : Need275) : Need279 := by
  intro F _ _ x ha
  have last : orig279=coreRows++[0x800000000080001000000000000001e] := by decide +kernel
  have h : vanishes x := by
    intro u hu
    apply ha
    rw [last,List.mem_append]
    exact .inl hu
  have z : x 1=0 := (components cb cr x h).2.1
  have e := ha 0x800000000080001000000000000001e (by rw [last];exact List.mem_append_right _ (List.mem_singleton_self _))
  have v : unpackSPoly 2502 0x800000000080001000000000000001e=[(0,30),(35184372088864,1)] := by decide +kernel
  rw [v] at e
  norm_num [evalSPoly,evalMKey,z] at e
  have hc : (31:F)=0 := char_eq
  apply one_ne_zero (α:=F)
  linear_combination hc-e

#print axioms derive279
end Common
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
