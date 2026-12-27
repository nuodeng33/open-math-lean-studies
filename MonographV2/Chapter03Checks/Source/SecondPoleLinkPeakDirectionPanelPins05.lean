import BReflection.TransferCerts.Batch03
import SecondPoleLinkPeakDirectionRowAgreement
import SecondPoleLinkPeakDirectionRequirements
import BReflection.TransferCerts.Batch01
import BReflection.TransferCerts.Batch02
import BReflection.TransferCerts.Batch06
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch09
import BReflection.TransferCerts.Batch13
import BReflection.TransferCerts.Batch14

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te1000w : Key := ⟨1,none,false,false,0⟩
def p_te1000w : Wiring 10 where
  slot := ![2,3,1,4,5,7,6,1,8,9,10]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 8
    | 7 => 9
    | 8 => 10
    | _ => 0
  limit := 9

#print axioms k_te1000w
#print axioms p_te1000w

theorem prefix_te1000w : p_te1000w.ok k_te1000w 2502 [0,1,2,3,4,5,6,7,8,9,10] (Pending.orig272.take 11)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te1000w

theorem force_te1000w_b (B : Pending.Boundary) (h : Marked k_te1000w x) : x 8=7 := by
  have e : Pending.orig272=Pending.orig272.take 11 ++ [0x8001000000000010800000000000018000000000000001e] := by decide +kernel
  have eq : Pending.excludes 10 2502 Pending.orig272 := B.e272
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1000w) (k:=k_te1000w) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig272.take 11) (fuel:=2502) prefix_te1000w eq h 8 7 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x8001000000000010800000000000018000000000000001e=[(0,30),(32^9,24),(32^6+32^9,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 10 0 (32^6) (32^9) (by decide) (by decide),
    unit_var _ 10 0 6 (by decide),unit_var _ 10 0 9 (by decide)]
  exact inverse_seven ht

#print axioms force_te1000w_b

theorem force_te1000w_d (B : Pending.Boundary) (h : Marked k_te1000w x) : x 0=0 := by
  have e : Pending.orig273=Pending.orig273.take 11 ++ [0x800000000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 10 2502 Pending.orig273 := B.e273
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1000w) (k:=k_te1000w) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig273.take 11) (fuel:=2502) (Wiring.same_rows prefix_te1000w (by decide +kernel)) eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x800000000004001000000000000001e=[(0,30),(32^0+32^9,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 10 0 (32^0) (32^9) (by decide) (by decide),
    unit_var _ 10 0 0 (by decide),unit_var _ 10 0 9 (by decide)]
  exact inverse_zero ht

#print axioms force_te1000w_d

theorem force_te1000w_g (h : Marked k_te1000w x) : x 9=0 := by
  have e : TransferCerts.sys274_reflection_tenth_complete_te1000w_g_orig=TransferCerts.sys274_reflection_tenth_complete_te1000w_g_orig.take 11 ++ [0x802000000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 10 36 TransferCerts.sys274_reflection_tenth_complete_te1000w_g_orig := Pending.from_unit TransferCerts.sys274_reflection_tenth_complete_te1000w_g_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1000w) (k:=k_te1000w) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys274_reflection_tenth_complete_te1000w_g_orig.take 11) (fuel:=36) (Wiring.same_rows prefix_te1000w (by decide +kernel)) eq h 9 0 ?_
  intro t ht
  rw [show unpackSPoly 36 0x802000000000001000000000000001e=[(0,30),(32^7+32^9,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 10 0 (32^7) (32^9) (by decide) (by decide),
    unit_var _ 10 0 7 (by decide),unit_var _ 10 0 9 (by decide)]
  exact inverse_zero ht

#print axioms force_te1000w_g

theorem force_te1000w_r (B : Pending.Boundary) (h : Marked k_te1000w x) : x 10=0 := by
  have e : Pending.orig275=Pending.orig275.take 11 ++ [0x840000000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 10 2502 Pending.orig275 := B.e275
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1000w) (k:=k_te1000w) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig275.take 11) (fuel:=2502) (Wiring.same_rows prefix_te1000w (by decide +kernel)) eq h 10 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x840000000000001000000000000001e=[(0,30),(32^8+32^9,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 10 0 (32^8) (32^9) (by decide) (by decide),
    unit_var _ 10 0 8 (by decide),unit_var _ 10 0 9 (by decide)]
  exact inverse_zero ht

#print axioms force_te1000w_r

theorem force_te1000w_s (B : Pending.Boundary) (h : Marked k_te1000w x) : x 5=0 := by
  have e : Pending.orig276=Pending.orig276.take 11 ++ [0x800008000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 10 2502 Pending.orig276 := B.e276
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1000w) (k:=k_te1000w) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig276.take 11) (fuel:=2502) (Wiring.same_rows prefix_te1000w (by decide +kernel)) eq h 5 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x800008000000001000000000000001e=[(0,30),(32^5+32^9,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 10 0 (32^5) (32^9) (by decide) (by decide),
    unit_var _ 10 0 5 (by decide),unit_var _ 10 0 9 (by decide)]
  exact inverse_zero ht

#print axioms force_te1000w_s

theorem force_te1000w_t (B : Pending.Boundary) (h : Marked k_te1000w x) : x 3=0 := by
  have e : Pending.orig277=Pending.orig277.take 11 ++ [0x800000001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 10 2502 Pending.orig277 := B.e277
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1000w) (k:=k_te1000w) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig277.take 11) (fuel:=2502) (Wiring.same_rows prefix_te1000w (by decide +kernel)) eq h 3 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x800000001000001000000000000001e=[(0,30),(32^2+32^9,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 10 0 (32^2) (32^9) (by decide) (by decide),
    unit_var _ 10 0 2 (by decide),unit_var _ 10 0 9 (by decide)]
  exact inverse_zero ht

#print axioms force_te1000w_t

theorem force_te1000w_u (B : Pending.Boundary) (h : Marked k_te1000w x) : x 4=0 := by
  have e : Pending.orig278=Pending.orig278.take 11 ++ [0x800000020000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 10 2502 Pending.orig278 := B.e278
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1000w) (k:=k_te1000w) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig278.take 11) (fuel:=2502) (Wiring.same_rows prefix_te1000w (by decide +kernel)) eq h 4 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x800000020000001000000000000001e=[(0,30),(32^3+32^9,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 10 0 (32^3) (32^9) (by decide) (by decide),
    unit_var _ 10 0 3 (by decide),unit_var _ 10 0 9 (by decide)]
  exact inverse_zero ht

#print axioms force_te1000w_u

theorem force_te1000w_x (B : Pending.Boundary) (h : Marked k_te1000w x) : x 1=0 := by
  have e : Pending.orig279=Pending.orig279.take 11 ++ [0x800000000080001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 10 2502 Pending.orig279 := B.e279
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1000w) (k:=k_te1000w) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig279.take 11) (fuel:=2502) (Wiring.same_rows prefix_te1000w (by decide +kernel)) eq h 1 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x800000000080001000000000000001e=[(0,30),(32^1+32^9,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 10 0 (32^1) (32^9) (by decide) (by decide),
    unit_var _ 10 0 1 (by decide),unit_var _ 10 0 9 (by decide)]
  exact inverse_zero ht

#print axioms force_te1000w_x

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te1001w : Key := ⟨1,none,false,true,0⟩
def p_te1001w : Wiring 9 where
  slot := ![2,3,1,4,5,6,1,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te1001w
#print axioms p_te1001w

theorem prefix_te1001w : p_te1001w.ok k_te1001w 13 [0,1,2,3,5,6,7,8,9,10] (TransferCerts.sys281_reflection_tenth_complete_te1001w_b_orig.take 10)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te1001w

theorem force_te1001w_b (h : Marked k_te1001w x) : x 8=7 := by
  have e : TransferCerts.sys281_reflection_tenth_complete_te1001w_b_orig=TransferCerts.sys281_reflection_tenth_complete_te1001w_b_orig.take 10 ++ [0x400080000000010040000000000018000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 13 TransferCerts.sys281_reflection_tenth_complete_te1001w_b_orig := Pending.from_unit TransferCerts.sys281_reflection_tenth_complete_te1001w_b_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1001w) (k:=k_te1001w) (rows:=[0,1,2,3,5,6,7,8,9,10])
    (raw:=TransferCerts.sys281_reflection_tenth_complete_te1001w_b_orig.take 10) (fuel:=13) prefix_te1001w eq h 8 7 ?_
  intro t ht
  rw [show unpackSPoly 13 0x400080000000010040000000000018000000000000001e=[(0,30),(32^8,24),(32^5+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^5) (32^8) (by decide) (by decide),
    unit_var _ 9 0 5 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_seven ht

#print axioms force_te1001w_b

theorem force_te1001w_d (h : Marked k_te1001w x) : x 0=0 := by
  have e : TransferCerts.sys282_reflection_tenth_complete_te1001w_d_orig=TransferCerts.sys282_reflection_tenth_complete_te1001w_d_orig.take 10 ++ [0x40000000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 13 TransferCerts.sys282_reflection_tenth_complete_te1001w_d_orig := Pending.from_unit TransferCerts.sys282_reflection_tenth_complete_te1001w_d_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1001w) (k:=k_te1001w) (rows:=[0,1,2,3,5,6,7,8,9,10])
    (raw:=TransferCerts.sys282_reflection_tenth_complete_te1001w_d_orig.take 10) (fuel:=13) (Wiring.same_rows prefix_te1001w (by decide +kernel)) eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 13 0x40000000004001000000000000001e=[(0,30),(32^0+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^0) (32^8) (by decide) (by decide),
    unit_var _ 9 0 0 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te1001w_d

theorem force_te1001w_g (h : Marked k_te1001w x) : x 9=0 := by
  have e : TransferCerts.sys283_reflection_tenth_complete_te1001w_g_orig=TransferCerts.sys283_reflection_tenth_complete_te1001w_g_orig.take 10 ++ [0x40100000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 13 TransferCerts.sys283_reflection_tenth_complete_te1001w_g_orig := Pending.from_unit TransferCerts.sys283_reflection_tenth_complete_te1001w_g_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1001w) (k:=k_te1001w) (rows:=[0,1,2,3,5,6,7,8,9,10])
    (raw:=TransferCerts.sys283_reflection_tenth_complete_te1001w_g_orig.take 10) (fuel:=13) (Wiring.same_rows prefix_te1001w (by decide +kernel)) eq h 9 0 ?_
  intro t ht
  rw [show unpackSPoly 13 0x40100000000001000000000000001e=[(0,30),(32^6+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^6) (32^8) (by decide) (by decide),
    unit_var _ 9 0 6 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te1001w_g

theorem force_te1001w_r (h : Marked k_te1001w x) : x 10=0 := by
  have e : TransferCerts.sys284_reflection_tenth_complete_te1001w_r_orig=TransferCerts.sys284_reflection_tenth_complete_te1001w_r_orig.take 10 ++ [0x42000000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 13 TransferCerts.sys284_reflection_tenth_complete_te1001w_r_orig := Pending.from_unit TransferCerts.sys284_reflection_tenth_complete_te1001w_r_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1001w) (k:=k_te1001w) (rows:=[0,1,2,3,5,6,7,8,9,10])
    (raw:=TransferCerts.sys284_reflection_tenth_complete_te1001w_r_orig.take 10) (fuel:=13) (Wiring.same_rows prefix_te1001w (by decide +kernel)) eq h 10 0 ?_
  intro t ht
  rw [show unpackSPoly 13 0x42000000000001000000000000001e=[(0,30),(32^7+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^7) (32^8) (by decide) (by decide),
    unit_var _ 9 0 7 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te1001w_r

theorem force_te1001w_s (h : Marked k_te1001w x) : x 5=0 := by
  have e : TransferCerts.sys285_reflection_tenth_complete_te1001w_s_orig=TransferCerts.sys285_reflection_tenth_complete_te1001w_s_orig.take 10 ++ [0x40000400000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 13 TransferCerts.sys285_reflection_tenth_complete_te1001w_s_orig := Pending.from_unit TransferCerts.sys285_reflection_tenth_complete_te1001w_s_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1001w) (k:=k_te1001w) (rows:=[0,1,2,3,5,6,7,8,9,10])
    (raw:=TransferCerts.sys285_reflection_tenth_complete_te1001w_s_orig.take 10) (fuel:=13) (Wiring.same_rows prefix_te1001w (by decide +kernel)) eq h 5 0 ?_
  intro t ht
  rw [show unpackSPoly 13 0x40000400000001000000000000001e=[(0,30),(32^4+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^4) (32^8) (by decide) (by decide),
    unit_var _ 9 0 4 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te1001w_s

theorem force_te1001w_t (h : Marked k_te1001w x) : x 3=0 := by
  have e : TransferCerts.sys286_reflection_tenth_complete_te1001w_t_orig=TransferCerts.sys286_reflection_tenth_complete_te1001w_t_orig.take 10 ++ [0x40000001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 13 TransferCerts.sys286_reflection_tenth_complete_te1001w_t_orig := Pending.from_unit TransferCerts.sys286_reflection_tenth_complete_te1001w_t_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1001w) (k:=k_te1001w) (rows:=[0,1,2,3,5,6,7,8,9,10])
    (raw:=TransferCerts.sys286_reflection_tenth_complete_te1001w_t_orig.take 10) (fuel:=13) (Wiring.same_rows prefix_te1001w (by decide +kernel)) eq h 3 0 ?_
  intro t ht
  rw [show unpackSPoly 13 0x40000001000001000000000000001e=[(0,30),(32^2+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^2) (32^8) (by decide) (by decide),
    unit_var _ 9 0 2 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te1001w_t

theorem force_te1001w_u (h : Marked k_te1001w x) : x 4=0 := by
  have e : TransferCerts.sys287_reflection_tenth_complete_te1001w_u_orig=TransferCerts.sys287_reflection_tenth_complete_te1001w_u_orig.take 10 ++ [0x40000020000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 13 TransferCerts.sys287_reflection_tenth_complete_te1001w_u_orig := Pending.from_unit TransferCerts.sys287_reflection_tenth_complete_te1001w_u_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1001w) (k:=k_te1001w) (rows:=[0,1,2,3,5,6,7,8,9,10])
    (raw:=TransferCerts.sys287_reflection_tenth_complete_te1001w_u_orig.take 10) (fuel:=13) (Wiring.same_rows prefix_te1001w (by decide +kernel)) eq h 4 0 ?_
  intro t ht
  rw [show unpackSPoly 13 0x40000020000001000000000000001e=[(0,30),(32^3+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^3) (32^8) (by decide) (by decide),
    unit_var _ 9 0 3 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te1001w_u

theorem force_te1001w_x (h : Marked k_te1001w x) : x 1=0 := by
  have e : TransferCerts.sys288_reflection_tenth_complete_te1001w_x_orig=TransferCerts.sys288_reflection_tenth_complete_te1001w_x_orig.take 10 ++ [0x40000000080001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 13 TransferCerts.sys288_reflection_tenth_complete_te1001w_x_orig := Pending.from_unit TransferCerts.sys288_reflection_tenth_complete_te1001w_x_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te1001w) (k:=k_te1001w) (rows:=[0,1,2,3,5,6,7,8,9,10])
    (raw:=TransferCerts.sys288_reflection_tenth_complete_te1001w_x_orig.take 10) (fuel:=13) (Wiring.same_rows prefix_te1001w (by decide +kernel)) eq h 1 0 ?_
  intro t ht
  rw [show unpackSPoly 13 0x40000000080001000000000000001e=[(0,30),(32^1+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^1) (32^8) (by decide) (by decide),
    unit_var _ 9 0 1 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te1001w_x

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
