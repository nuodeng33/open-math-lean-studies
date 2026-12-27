import BReflection.TransferCerts.Batch01
import BReflection.TransferCerts.Batch02
import BReflection.TransferCerts.Batch03
import BReflection.TransferCerts.Batch10
import BReflection.TransferCerts.Batch11
import BReflection.TransferCerts.Batch12
import BReflection.TransferCerts.Batch14
import SecondPoleLinkPeakDirectionRowAgreement
import BReflection.TransferCerts.Batch13
import BReflection.TransferCerts.Batch04
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch08

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te2000w : Key := ⟨2,none,false,false,0⟩
def p_te2000w : Wiring 9 where
  slot := ![2,3,0,4,5,1,6,1,7,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te2000w
#print axioms p_te2000w

theorem prefix_te2000w : p_te2000w.ok k_te2000w 19 [1,2,3,4,5,6,7,8,9,10] (TransferCerts.sys305_reflection_tenth_complete_te2000w_b_orig.take 10)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te2000w

theorem force_te2000w_b (h : Marked k_te2000w x) : x 8=9 := by
  have e : TransferCerts.sys305_reflection_tenth_complete_te2000w_b_orig=TransferCerts.sys305_reflection_tenth_complete_te2000w_b_orig.take 10 ++ [0x400080000000010040000000000016000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 19 TransferCerts.sys305_reflection_tenth_complete_te2000w_b_orig := Pending.from_unit TransferCerts.sys305_reflection_tenth_complete_te2000w_b_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2000w) (d:=k_te2000w) (rows:=[1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys305_reflection_tenth_complete_te2000w_b_orig.take 10) (fuel:=19) prefix_te2000w eq h 8 9 ?_
  intro t ht
  rw [show unpackSPoly 19 0x400080000000010040000000000016000000000000001e=[(0,30),(32^8,22),(32^5+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^5) (32^8) (by decide) (by decide),
    unit_var _ 9 0 5 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_nine ht

#print axioms force_te2000w_b

theorem force_te2000w_c (h : Marked k_te2000w x) : x 6=0 := by
  have e : TransferCerts.sys306_reflection_tenth_complete_te2000w_c_orig=TransferCerts.sys306_reflection_tenth_complete_te2000w_c_orig.take 10 ++ [0x40000400000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 19 TransferCerts.sys306_reflection_tenth_complete_te2000w_c_orig := Pending.from_unit TransferCerts.sys306_reflection_tenth_complete_te2000w_c_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2000w) (d:=k_te2000w) (rows:=[1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys306_reflection_tenth_complete_te2000w_c_orig.take 10) (fuel:=19) (Wiring.same_rows prefix_te2000w (by decide +kernel)) eq h 6 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x40000400000001000000000000001e=[(0,30),(32^4+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^4) (32^8) (by decide) (by decide),
    unit_var _ 9 0 4 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te2000w_c

theorem force_te2000w_d (h : Marked k_te2000w x) : x 0=0 := by
  have e : TransferCerts.sys307_reflection_tenth_complete_te2000w_d_orig=TransferCerts.sys307_reflection_tenth_complete_te2000w_d_orig.take 10 ++ [0x40000000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 19 TransferCerts.sys307_reflection_tenth_complete_te2000w_d_orig := Pending.from_unit TransferCerts.sys307_reflection_tenth_complete_te2000w_d_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2000w) (d:=k_te2000w) (rows:=[1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys307_reflection_tenth_complete_te2000w_d_orig.take 10) (fuel:=19) (Wiring.same_rows prefix_te2000w (by decide +kernel)) eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x40000000004001000000000000001e=[(0,30),(32^0+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^0) (32^8) (by decide) (by decide),
    unit_var _ 9 0 0 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te2000w_d

theorem force_te2000w_g (h : Marked k_te2000w x) : x 9=0 := by
  have e : TransferCerts.sys308_reflection_tenth_complete_te2000w_g_orig=TransferCerts.sys308_reflection_tenth_complete_te2000w_g_orig.take 10 ++ [0x40100000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 19 TransferCerts.sys308_reflection_tenth_complete_te2000w_g_orig := Pending.from_unit TransferCerts.sys308_reflection_tenth_complete_te2000w_g_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2000w) (d:=k_te2000w) (rows:=[1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys308_reflection_tenth_complete_te2000w_g_orig.take 10) (fuel:=19) (Wiring.same_rows prefix_te2000w (by decide +kernel)) eq h 9 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x40100000000001000000000000001e=[(0,30),(32^6+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^6) (32^8) (by decide) (by decide),
    unit_var _ 9 0 6 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te2000w_g

theorem force_te2000w_r (h : Marked k_te2000w x) : x 10=0 := by
  have e : TransferCerts.sys309_reflection_tenth_complete_te2000w_r_orig=TransferCerts.sys309_reflection_tenth_complete_te2000w_r_orig.take 10 ++ [0x42000000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 19 TransferCerts.sys309_reflection_tenth_complete_te2000w_r_orig := Pending.from_unit TransferCerts.sys309_reflection_tenth_complete_te2000w_r_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2000w) (d:=k_te2000w) (rows:=[1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys309_reflection_tenth_complete_te2000w_r_orig.take 10) (fuel:=19) (Wiring.same_rows prefix_te2000w (by decide +kernel)) eq h 10 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x42000000000001000000000000001e=[(0,30),(32^7+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^7) (32^8) (by decide) (by decide),
    unit_var _ 9 0 7 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te2000w_r

theorem force_te2000w_t (h : Marked k_te2000w x) : x 3=0 := by
  have e : TransferCerts.sys310_reflection_tenth_complete_te2000w_t_orig=TransferCerts.sys310_reflection_tenth_complete_te2000w_t_orig.take 10 ++ [0x40000001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 19 TransferCerts.sys310_reflection_tenth_complete_te2000w_t_orig := Pending.from_unit TransferCerts.sys310_reflection_tenth_complete_te2000w_t_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2000w) (d:=k_te2000w) (rows:=[1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys310_reflection_tenth_complete_te2000w_t_orig.take 10) (fuel:=19) (Wiring.same_rows prefix_te2000w (by decide +kernel)) eq h 3 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x40000001000001000000000000001e=[(0,30),(32^2+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^2) (32^8) (by decide) (by decide),
    unit_var _ 9 0 2 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te2000w_t

theorem force_te2000w_x (h : Marked k_te2000w x) : x 1=0 := by
  have e : TransferCerts.sys311_reflection_tenth_complete_te2000w_x_orig=TransferCerts.sys311_reflection_tenth_complete_te2000w_x_orig.take 10 ++ [0x40000000080001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 19 TransferCerts.sys311_reflection_tenth_complete_te2000w_x_orig := Pending.from_unit TransferCerts.sys311_reflection_tenth_complete_te2000w_x_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2000w) (d:=k_te2000w) (rows:=[1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys311_reflection_tenth_complete_te2000w_x_orig.take 10) (fuel:=19) (Wiring.same_rows prefix_te2000w (by decide +kernel)) eq h 1 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x40000000080001000000000000001e=[(0,30),(32^1+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^1) (32^8) (by decide) (by decide),
    unit_var _ 9 0 1 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te2000w_x

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te2010w : Key := ⟨2,none,true,false,0⟩
def p_te2010w : Wiring 8 where
  slot := ![2,3,0,4,1,1,5,1,6,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 8
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te2010w
#print axioms p_te2010w

theorem prefix_te2010w : p_te2010w.ok k_te2010w 19 [2,4,5,6,7,8,9,10] (TransferCerts.sys313_reflection_tenth_complete_te2010w_b_orig.take 8)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te2010w

theorem force_te2010w_b (h : Marked k_te2010w x) : x 8=9 := by
  have e : TransferCerts.sys313_reflection_tenth_complete_te2010w_b_orig=TransferCerts.sys313_reflection_tenth_complete_te2010w_b_orig.take 8 ++ [0x20004000000010002000000000016000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 19 TransferCerts.sys313_reflection_tenth_complete_te2010w_b_orig := Pending.from_unit TransferCerts.sys313_reflection_tenth_complete_te2010w_b_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2010w) (d:=k_te2010w) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys313_reflection_tenth_complete_te2010w_b_orig.take 8) (fuel:=19) prefix_te2010w eq h 8 9 ?_
  intro t ht
  rw [show unpackSPoly 19 0x20004000000010002000000000016000000000000001e=[(0,30),(32^7,22),(32^4+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^4) (32^7) (by decide) (by decide),
    unit_var _ 8 0 4 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_nine ht

#print axioms force_te2010w_b

theorem force_te2010w_c (h : Marked k_te2010w x) : x 6=0 := by
  have e : TransferCerts.sys314_reflection_tenth_complete_te2010w_c_orig=TransferCerts.sys314_reflection_tenth_complete_te2010w_c_orig.take 8 ++ [0x2000020000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 19 TransferCerts.sys314_reflection_tenth_complete_te2010w_c_orig := Pending.from_unit TransferCerts.sys314_reflection_tenth_complete_te2010w_c_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2010w) (d:=k_te2010w) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys314_reflection_tenth_complete_te2010w_c_orig.take 8) (fuel:=19) (Wiring.same_rows prefix_te2010w (by decide +kernel)) eq h 6 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x2000020000001000000000000001e=[(0,30),(32^3+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^3) (32^7) (by decide) (by decide),
    unit_var _ 8 0 3 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te2010w_c

theorem force_te2010w_d (h : Marked k_te2010w x) : x 0=0 := by
  have e : TransferCerts.sys315_reflection_tenth_complete_te2010w_d_orig=TransferCerts.sys315_reflection_tenth_complete_te2010w_d_orig.take 8 ++ [0x2000000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 19 TransferCerts.sys315_reflection_tenth_complete_te2010w_d_orig := Pending.from_unit TransferCerts.sys315_reflection_tenth_complete_te2010w_d_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2010w) (d:=k_te2010w) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys315_reflection_tenth_complete_te2010w_d_orig.take 8) (fuel:=19) (Wiring.same_rows prefix_te2010w (by decide +kernel)) eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x2000000004001000000000000001e=[(0,30),(32^0+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^0) (32^7) (by decide) (by decide),
    unit_var _ 8 0 0 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te2010w_d

theorem force_te2010w_g (h : Marked k_te2010w x) : x 9=0 := by
  have e : TransferCerts.sys316_reflection_tenth_complete_te2010w_g_orig=TransferCerts.sys316_reflection_tenth_complete_te2010w_g_orig.take 8 ++ [0x2008000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 19 TransferCerts.sys316_reflection_tenth_complete_te2010w_g_orig := Pending.from_unit TransferCerts.sys316_reflection_tenth_complete_te2010w_g_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2010w) (d:=k_te2010w) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys316_reflection_tenth_complete_te2010w_g_orig.take 8) (fuel:=19) (Wiring.same_rows prefix_te2010w (by decide +kernel)) eq h 9 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x2008000000001000000000000001e=[(0,30),(32^5+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^5) (32^7) (by decide) (by decide),
    unit_var _ 8 0 5 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te2010w_g

theorem force_te2010w_r (h : Marked k_te2010w x) : x 10=0 := by
  have e : TransferCerts.sys317_reflection_tenth_complete_te2010w_r_orig=TransferCerts.sys317_reflection_tenth_complete_te2010w_r_orig.take 8 ++ [0x2100000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 19 TransferCerts.sys317_reflection_tenth_complete_te2010w_r_orig := Pending.from_unit TransferCerts.sys317_reflection_tenth_complete_te2010w_r_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2010w) (d:=k_te2010w) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys317_reflection_tenth_complete_te2010w_r_orig.take 8) (fuel:=19) (Wiring.same_rows prefix_te2010w (by decide +kernel)) eq h 10 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x2100000000001000000000000001e=[(0,30),(32^6+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^6) (32^7) (by decide) (by decide),
    unit_var _ 8 0 6 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te2010w_r

theorem force_te2010w_t (h : Marked k_te2010w x) : x 3=0 := by
  have e : TransferCerts.sys318_reflection_tenth_complete_te2010w_t_orig=TransferCerts.sys318_reflection_tenth_complete_te2010w_t_orig.take 8 ++ [0x2000001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 19 TransferCerts.sys318_reflection_tenth_complete_te2010w_t_orig := Pending.from_unit TransferCerts.sys318_reflection_tenth_complete_te2010w_t_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2010w) (d:=k_te2010w) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys318_reflection_tenth_complete_te2010w_t_orig.take 8) (fuel:=19) (Wiring.same_rows prefix_te2010w (by decide +kernel)) eq h 3 0 ?_
  intro t ht
  rw [show unpackSPoly 19 0x2000001000001000000000000001e=[(0,30),(32^2+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^2) (32^7) (by decide) (by decide),
    unit_var _ 8 0 2 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te2010w_t

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te2310b : Key := ⟨2,some 1,true,false,1⟩
def p_te2310b : Wiring 6 where
  slot := ![2,1,0,3,1,1,4,0,1,5,6]
  back j := match j with
    | 0 => 0
    | 1 => 3
    | 2 => 6
    | 3 => 9
    | 4 => 10
    | _ => 0
  limit := 5

#print axioms k_te2310b
#print axioms p_te2310b

theorem prefix_te2310b : p_te2310b.ok k_te2310b 16 [2,4,5,6,7,8,9,10] (TransferCerts.sys324_reflection_tenth_complete_te2310b_c_orig.take 8)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te2310b

theorem force_te2310b_c (h : Marked k_te2310b x) : x 6=0 := by
  have e : TransferCerts.sys324_reflection_tenth_complete_te2310b_c_orig=TransferCerts.sys324_reflection_tenth_complete_te2310b_c_orig.take 8 ++ [0x8001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys324_reflection_tenth_complete_te2310b_c_orig := Pending.from_unit TransferCerts.sys324_reflection_tenth_complete_te2310b_c_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2310b) (d:=k_te2310b) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys324_reflection_tenth_complete_te2310b_c_orig.take 8) (fuel:=16) prefix_te2310b eq h 6 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8001000001000000000000001e=[(0,30),(32^2+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^2) (32^5) (by decide) (by decide),
    unit_var _ 6 0 2 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te2310b_c

theorem force_te2310b_d (h : Marked k_te2310b x) : x 0=0 := by
  have e : TransferCerts.sys325_reflection_tenth_complete_te2310b_d_orig=TransferCerts.sys325_reflection_tenth_complete_te2310b_d_orig.take 8 ++ [0x8000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys325_reflection_tenth_complete_te2310b_d_orig := Pending.from_unit TransferCerts.sys325_reflection_tenth_complete_te2310b_d_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2310b) (d:=k_te2310b) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys325_reflection_tenth_complete_te2310b_d_orig.take 8) (fuel:=16) (Wiring.same_rows prefix_te2310b (by decide +kernel)) eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8000004001000000000000001e=[(0,30),(32^0+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^0) (32^5) (by decide) (by decide),
    unit_var _ 6 0 0 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te2310b_d

theorem force_te2310b_g (h : Marked k_te2310b x) : x 9=0 := by
  have e : TransferCerts.sys326_reflection_tenth_complete_te2310b_g_orig=TransferCerts.sys326_reflection_tenth_complete_te2310b_g_orig.take 8 ++ [0x8020000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys326_reflection_tenth_complete_te2310b_g_orig := Pending.from_unit TransferCerts.sys326_reflection_tenth_complete_te2310b_g_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2310b) (d:=k_te2310b) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys326_reflection_tenth_complete_te2310b_g_orig.take 8) (fuel:=16) (Wiring.same_rows prefix_te2310b (by decide +kernel)) eq h 9 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8020000001000000000000001e=[(0,30),(32^3+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^3) (32^5) (by decide) (by decide),
    unit_var _ 6 0 3 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te2310b_g

theorem force_te2310b_r (h : Marked k_te2310b x) : x 10=0 := by
  have e : TransferCerts.sys327_reflection_tenth_complete_te2310b_r_orig=TransferCerts.sys327_reflection_tenth_complete_te2310b_r_orig.take 8 ++ [0x8400000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys327_reflection_tenth_complete_te2310b_r_orig := Pending.from_unit TransferCerts.sys327_reflection_tenth_complete_te2310b_r_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2310b) (d:=k_te2310b) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys327_reflection_tenth_complete_te2310b_r_orig.take 8) (fuel:=16) (Wiring.same_rows prefix_te2310b (by decide +kernel)) eq h 10 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8400000001000000000000001e=[(0,30),(32^4+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^4) (32^5) (by decide) (by decide),
    unit_var _ 6 0 4 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te2310b_r

theorem force_te2310b_t (h : Marked k_te2310b x) : x 3=0 := by
  have e : TransferCerts.sys328_reflection_tenth_complete_te2310b_t_orig=TransferCerts.sys328_reflection_tenth_complete_te2310b_t_orig.take 8 ++ [0x8000080001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys328_reflection_tenth_complete_te2310b_t_orig := Pending.from_unit TransferCerts.sys328_reflection_tenth_complete_te2310b_t_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te2310b) (d:=k_te2310b) (rows:=[2,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys328_reflection_tenth_complete_te2310b_t_orig.take 8) (fuel:=16) (Wiring.same_rows prefix_te2310b (by decide +kernel)) eq h 3 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8000080001000000000000001e=[(0,30),(32^1+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^1) (32^5) (by decide) (by decide),
    unit_var _ 6 0 1 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te2310b_t

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
