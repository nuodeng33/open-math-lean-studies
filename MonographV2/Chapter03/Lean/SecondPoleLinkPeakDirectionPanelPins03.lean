import SecondPoleLinkPeakDirectionRowAgreement
import SecondPoleLinkPeakDirectionRequirements
import BReflection.TransferCerts.Batch01
import BReflection.TransferCerts.Batch03
import BReflection.TransferCerts.Batch06
import BReflection.TransferCerts.Batch14
import BReflection.TransferCerts.Batch04
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch13
import BReflection.TransferCerts.Batch05
import BReflection.TransferCerts.Batch11

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0300b : Key := ⟨0,some 1,false,false,1⟩
def p_te0300b : Wiring 9 where
  slot := ![2,1,3,4,5,7,6,0,1,8,9]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 5
    | 6 => 9
    | 7 => 10
    | _ => 0
  limit := 8

#print axioms k_te0300b
#print axioms p_te0300b

theorem prefix_te0300b : p_te0300b.ok k_te0300b 2502 [0,1,2,3,4,5,6,7,8,9,10] (Pending.orig234.take 11)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te0300b

theorem force_te0300b_c (B : Pending.Boundary) (h : Marked k_te0300b x) : x 6=0 := by
  have e : Pending.orig234=Pending.orig234.take 11 ++ [0x40000400000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 2502 Pending.orig234 := B.e234
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0300b) (d:=k_te0300b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig234.take 11) (fuel:=2502) prefix_te0300b eq h 6 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x40000400000001000000000000001e=[(0,30),(32^4+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^4) (32^8) (by decide) (by decide),
    unit_var _ 9 0 4 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te0300b_c

theorem force_te0300b_d (B : Pending.Boundary) (h : Marked k_te0300b x) : x 0=0 := by
  have e : Pending.orig235=Pending.orig235.take 11 ++ [0x40000000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 2502 Pending.orig235 := B.e235
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0300b) (d:=k_te0300b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig235.take 11) (fuel:=2502) (Wiring.same_rows prefix_te0300b (by decide +kernel)) eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x40000000004001000000000000001e=[(0,30),(32^0+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^0) (32^8) (by decide) (by decide),
    unit_var _ 9 0 0 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te0300b_d

theorem force_te0300b_t (B : Pending.Boundary) (h : Marked k_te0300b x) : x 3=0 := by
  have e : Pending.orig236=Pending.orig236.take 11 ++ [0x40000001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 9 2502 Pending.orig236 := B.e236
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0300b) (d:=k_te0300b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=Pending.orig236.take 11) (fuel:=2502) (Wiring.same_rows prefix_te0300b (by decide +kernel)) eq h 3 0 ?_
  intro t ht
  rw [show unpackSPoly 2502 0x40000001000001000000000000001e=[(0,30),(32^2+32^8,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 9 0 (32^2) (32^8) (by decide) (by decide),
    unit_var _ 9 0 2 (by decide),unit_var _ 9 0 8 (by decide)]
  exact inverse_zero ht

#print axioms force_te0300b_t

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0310r : Key := ⟨0,some 1,true,false,3⟩
def p_te0310r : Wiring 6 where
  slot := ![2,1,3,4,1,6,5,0,0,0,1]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 6
    | 4 => 5
    | _ => 0
  limit := 5

#print axioms k_te0310r
#print axioms p_te0310r

theorem prefix_te0310r : p_te0310r.ok k_te0310r 16 [1,4,5,6,7,8,9,10] (TransferCerts.sys242_reflection_tenth_complete_te0310r_c_orig.take 8)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te0310r

theorem force_te0310r_c (h : Marked k_te0310r x) : x 6=0 := by
  have e : TransferCerts.sys242_reflection_tenth_complete_te0310r_c_orig=TransferCerts.sys242_reflection_tenth_complete_te0310r_c_orig.take 8 ++ [0x8020000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys242_reflection_tenth_complete_te0310r_c_orig := Pending.from_unit TransferCerts.sys242_reflection_tenth_complete_te0310r_c_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0310r) (d:=k_te0310r) (rows:=[1,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys242_reflection_tenth_complete_te0310r_c_orig.take 8) (fuel:=16) prefix_te0310r eq h 6 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8020000001000000000000001e=[(0,30),(32^3+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^3) (32^5) (by decide) (by decide),
    unit_var _ 6 0 3 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te0310r_c

theorem force_te0310r_d (h : Marked k_te0310r x) : x 0=0 := by
  have e : TransferCerts.sys243_reflection_tenth_complete_te0310r_d_orig=TransferCerts.sys243_reflection_tenth_complete_te0310r_d_orig.take 8 ++ [0x8000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys243_reflection_tenth_complete_te0310r_d_orig := Pending.from_unit TransferCerts.sys243_reflection_tenth_complete_te0310r_d_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0310r) (d:=k_te0310r) (rows:=[1,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys243_reflection_tenth_complete_te0310r_d_orig.take 8) (fuel:=16) (Wiring.same_rows prefix_te0310r (by decide +kernel)) eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8000004001000000000000001e=[(0,30),(32^0+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^0) (32^5) (by decide) (by decide),
    unit_var _ 6 0 0 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te0310r_d

theorem force_te0310r_f (h : Marked k_te0310r x) : x 2=0 := by
  have e : TransferCerts.sys244_reflection_tenth_complete_te0310r_f_orig=TransferCerts.sys244_reflection_tenth_complete_te0310r_f_orig.take 8 ++ [0x8000080001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys244_reflection_tenth_complete_te0310r_f_orig := Pending.from_unit TransferCerts.sys244_reflection_tenth_complete_te0310r_f_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0310r) (d:=k_te0310r) (rows:=[1,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys244_reflection_tenth_complete_te0310r_f_orig.take 8) (fuel:=16) (Wiring.same_rows prefix_te0310r (by decide +kernel)) eq h 2 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8000080001000000000000001e=[(0,30),(32^1+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^1) (32^5) (by decide) (by decide),
    unit_var _ 6 0 1 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te0310r_f

theorem force_te0310r_s (h : Marked k_te0310r x) : x 5=0 := by
  have e : TransferCerts.sys245_reflection_tenth_complete_te0310r_s_orig=TransferCerts.sys245_reflection_tenth_complete_te0310r_s_orig.take 8 ++ [0x8400000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys245_reflection_tenth_complete_te0310r_s_orig := Pending.from_unit TransferCerts.sys245_reflection_tenth_complete_te0310r_s_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0310r) (d:=k_te0310r) (rows:=[1,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys245_reflection_tenth_complete_te0310r_s_orig.take 8) (fuel:=16) (Wiring.same_rows prefix_te0310r (by decide +kernel)) eq h 5 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8400000001000000000000001e=[(0,30),(32^4+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^4) (32^5) (by decide) (by decide),
    unit_var _ 6 0 4 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te0310r_s

theorem force_te0310r_t (h : Marked k_te0310r x) : x 3=0 := by
  have e : TransferCerts.sys246_reflection_tenth_complete_te0310r_t_orig=TransferCerts.sys246_reflection_tenth_complete_te0310r_t_orig.take 8 ++ [0x8001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 6 16 TransferCerts.sys246_reflection_tenth_complete_te0310r_t_orig := Pending.from_unit TransferCerts.sys246_reflection_tenth_complete_te0310r_t_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0310r) (d:=k_te0310r) (rows:=[1,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys246_reflection_tenth_complete_te0310r_t_orig.take 8) (fuel:=16) (Wiring.same_rows prefix_te0310r (by decide +kernel)) eq h 3 0 ?_
  intro t ht
  rw [show unpackSPoly 16 0x8001000001000000000000001e=[(0,30),(32^2+32^5,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 6 0 (32^2) (32^5) (by decide) (by decide),
    unit_var _ 6 0 2 (by decide),unit_var _ 6 0 5 (by decide)]
  exact inverse_zero ht

#print axioms force_te0310r_t

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0401b : Key := ⟨0,some 2,false,true,1⟩
def p_te0401b : Wiring 8 where
  slot := ![2,4,3,1,5,6,1,0,1,7,8]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 5
    | 5 => 9
    | 6 => 10
    | _ => 0
  limit := 7

#print axioms k_te0401b
#print axioms p_te0401b

theorem prefix_te0401b : p_te0401b.ok k_te0401b 20 [0,1,2,3,4,5,6,7,8,9,10] (TransferCerts.sys253_reflection_tenth_complete_te0401b_d_orig.take 11)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te0401b

theorem force_te0401b_d (h : Marked k_te0401b x) : x 0=0 := by
  have e : TransferCerts.sys253_reflection_tenth_complete_te0401b_d_orig=TransferCerts.sys253_reflection_tenth_complete_te0401b_d_orig.take 11 ++ [0x2000000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 20 TransferCerts.sys253_reflection_tenth_complete_te0401b_d_orig := Pending.from_unit TransferCerts.sys253_reflection_tenth_complete_te0401b_d_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0401b) (d:=k_te0401b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys253_reflection_tenth_complete_te0401b_d_orig.take 11) (fuel:=20) prefix_te0401b eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 20 0x2000000004001000000000000001e=[(0,30),(32^0+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^0) (32^7) (by decide) (by decide),
    unit_var _ 8 0 0 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te0401b_d

theorem force_te0401b_f (h : Marked k_te0401b x) : x 2=0 := by
  have e : TransferCerts.sys254_reflection_tenth_complete_te0401b_f_orig=TransferCerts.sys254_reflection_tenth_complete_te0401b_f_orig.take 11 ++ [0x2000000080001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 24 TransferCerts.sys254_reflection_tenth_complete_te0401b_f_orig := Pending.from_unit TransferCerts.sys254_reflection_tenth_complete_te0401b_f_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0401b) (d:=k_te0401b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys254_reflection_tenth_complete_te0401b_f_orig.take 11) (fuel:=24) (Wiring.same_rows prefix_te0401b (by decide +kernel)) eq h 2 0 ?_
  intro t ht
  rw [show unpackSPoly 24 0x2000000080001000000000000001e=[(0,30),(32^1+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^1) (32^7) (by decide) (by decide),
    unit_var _ 8 0 1 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te0401b_f

theorem force_te0401b_g (h : Marked k_te0401b x) : x 9=0 := by
  have e : TransferCerts.sys255_reflection_tenth_complete_te0401b_g_orig=TransferCerts.sys255_reflection_tenth_complete_te0401b_g_orig.take 11 ++ [0x2008000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 20 TransferCerts.sys255_reflection_tenth_complete_te0401b_g_orig := Pending.from_unit TransferCerts.sys255_reflection_tenth_complete_te0401b_g_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0401b) (d:=k_te0401b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys255_reflection_tenth_complete_te0401b_g_orig.take 11) (fuel:=20) (Wiring.same_rows prefix_te0401b (by decide +kernel)) eq h 9 0 ?_
  intro t ht
  rw [show unpackSPoly 20 0x2008000000001000000000000001e=[(0,30),(32^5+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^5) (32^7) (by decide) (by decide),
    unit_var _ 8 0 5 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te0401b_g

theorem force_te0401b_r (h : Marked k_te0401b x) : x 10=0 := by
  have e : TransferCerts.sys256_reflection_tenth_complete_te0401b_r_orig=TransferCerts.sys256_reflection_tenth_complete_te0401b_r_orig.take 11 ++ [0x2100000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 20 TransferCerts.sys256_reflection_tenth_complete_te0401b_r_orig := Pending.from_unit TransferCerts.sys256_reflection_tenth_complete_te0401b_r_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0401b) (d:=k_te0401b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys256_reflection_tenth_complete_te0401b_r_orig.take 11) (fuel:=20) (Wiring.same_rows prefix_te0401b (by decide +kernel)) eq h 10 0 ?_
  intro t ht
  rw [show unpackSPoly 20 0x2100000000001000000000000001e=[(0,30),(32^6+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^6) (32^7) (by decide) (by decide),
    unit_var _ 8 0 6 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te0401b_r

theorem force_te0401b_s (h : Marked k_te0401b x) : x 5=0 := by
  have e : TransferCerts.sys257_reflection_tenth_complete_te0401b_s_orig=TransferCerts.sys257_reflection_tenth_complete_te0401b_s_orig.take 11 ++ [0x2000400000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 20 TransferCerts.sys257_reflection_tenth_complete_te0401b_s_orig := Pending.from_unit TransferCerts.sys257_reflection_tenth_complete_te0401b_s_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0401b) (d:=k_te0401b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys257_reflection_tenth_complete_te0401b_s_orig.take 11) (fuel:=20) (Wiring.same_rows prefix_te0401b (by decide +kernel)) eq h 5 0 ?_
  intro t ht
  rw [show unpackSPoly 20 0x2000400000001000000000000001e=[(0,30),(32^4+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^4) (32^7) (by decide) (by decide),
    unit_var _ 8 0 4 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te0401b_s

theorem force_te0401b_x (h : Marked k_te0401b x) : x 1=0 := by
  have e : TransferCerts.sys258_reflection_tenth_complete_te0401b_x_orig=TransferCerts.sys258_reflection_tenth_complete_te0401b_x_orig.take 11 ++ [0x2000001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 8 20 TransferCerts.sys258_reflection_tenth_complete_te0401b_x_orig := Pending.from_unit TransferCerts.sys258_reflection_tenth_complete_te0401b_x_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0401b) (d:=k_te0401b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys258_reflection_tenth_complete_te0401b_x_orig.take 11) (fuel:=20) (Wiring.same_rows prefix_te0401b (by decide +kernel)) eq h 1 0 ?_
  intro t ht
  rw [show unpackSPoly 20 0x2000001000001000000000000001e=[(0,30),(32^2+32^7,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 8 0 (32^2) (32^7) (by decide) (by decide),
    unit_var _ 8 0 2 (by decide),unit_var _ 8 0 7 (by decide)]
  exact inverse_zero ht

#print axioms force_te0401b_x

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

def k_te0411b : Key := ⟨0,some 2,true,true,1⟩
def p_te0411b : Wiring 7 where
  slot := ![2,4,3,1,1,5,1,0,1,6,7]
  back j := match j with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 5
    | 4 => 9
    | 5 => 10
    | _ => 0
  limit := 6

#print axioms k_te0411b
#print axioms p_te0411b

theorem prefix_te0411b : p_te0411b.ok k_te0411b 15 [0,1,2,3,4,5,6,7,8,9,10] (TransferCerts.sys263_reflection_tenth_complete_te0411b_d_orig.take 11)=true :=
  Wiring.rowwise (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
#print axioms prefix_te0411b

theorem force_te0411b_d (h : Marked k_te0411b x) : x 0=0 := by
  have e : TransferCerts.sys263_reflection_tenth_complete_te0411b_d_orig=TransferCerts.sys263_reflection_tenth_complete_te0411b_d_orig.take 11 ++ [0x100000004001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 7 15 TransferCerts.sys263_reflection_tenth_complete_te0411b_d_orig := Pending.from_unit TransferCerts.sys263_reflection_tenth_complete_te0411b_d_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0411b) (d:=k_te0411b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys263_reflection_tenth_complete_te0411b_d_orig.take 11) (fuel:=15) prefix_te0411b eq h 0 0 ?_
  intro t ht
  rw [show unpackSPoly 15 0x100000004001000000000000001e=[(0,30),(32^0+32^6,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 7 0 (32^0) (32^6) (by decide) (by decide),
    unit_var _ 7 0 0 (by decide),unit_var _ 7 0 6 (by decide)]
  exact inverse_zero ht

#print axioms force_te0411b_d

theorem force_te0411b_f (h : Marked k_te0411b x) : x 2=0 := by
  have e : TransferCerts.sys264_reflection_tenth_complete_te0411b_f_orig=TransferCerts.sys264_reflection_tenth_complete_te0411b_f_orig.take 11 ++ [0x100000080001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 7 15 TransferCerts.sys264_reflection_tenth_complete_te0411b_f_orig := Pending.from_unit TransferCerts.sys264_reflection_tenth_complete_te0411b_f_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0411b) (d:=k_te0411b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys264_reflection_tenth_complete_te0411b_f_orig.take 11) (fuel:=15) (Wiring.same_rows prefix_te0411b (by decide +kernel)) eq h 2 0 ?_
  intro t ht
  rw [show unpackSPoly 15 0x100000080001000000000000001e=[(0,30),(32^1+32^6,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 7 0 (32^1) (32^6) (by decide) (by decide),
    unit_var _ 7 0 1 (by decide),unit_var _ 7 0 6 (by decide)]
  exact inverse_zero ht

#print axioms force_te0411b_f

theorem force_te0411b_g (h : Marked k_te0411b x) : x 9=0 := by
  have e : TransferCerts.sys265_reflection_tenth_complete_te0411b_g_orig=TransferCerts.sys265_reflection_tenth_complete_te0411b_g_orig.take 11 ++ [0x100400000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 7 15 TransferCerts.sys265_reflection_tenth_complete_te0411b_g_orig := Pending.from_unit TransferCerts.sys265_reflection_tenth_complete_te0411b_g_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0411b) (d:=k_te0411b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys265_reflection_tenth_complete_te0411b_g_orig.take 11) (fuel:=15) (Wiring.same_rows prefix_te0411b (by decide +kernel)) eq h 9 0 ?_
  intro t ht
  rw [show unpackSPoly 15 0x100400000001000000000000001e=[(0,30),(32^4+32^6,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 7 0 (32^4) (32^6) (by decide) (by decide),
    unit_var _ 7 0 4 (by decide),unit_var _ 7 0 6 (by decide)]
  exact inverse_zero ht

#print axioms force_te0411b_g

theorem force_te0411b_r (h : Marked k_te0411b x) : x 10=0 := by
  have e : TransferCerts.sys266_reflection_tenth_complete_te0411b_r_orig=TransferCerts.sys266_reflection_tenth_complete_te0411b_r_orig.take 11 ++ [0x108000000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 7 15 TransferCerts.sys266_reflection_tenth_complete_te0411b_r_orig := Pending.from_unit TransferCerts.sys266_reflection_tenth_complete_te0411b_r_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0411b) (d:=k_te0411b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys266_reflection_tenth_complete_te0411b_r_orig.take 11) (fuel:=15) (Wiring.same_rows prefix_te0411b (by decide +kernel)) eq h 10 0 ?_
  intro t ht
  rw [show unpackSPoly 15 0x108000000001000000000000001e=[(0,30),(32^5+32^6,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 7 0 (32^5) (32^6) (by decide) (by decide),
    unit_var _ 7 0 5 (by decide),unit_var _ 7 0 6 (by decide)]
  exact inverse_zero ht

#print axioms force_te0411b_r

theorem force_te0411b_s (h : Marked k_te0411b x) : x 5=0 := by
  have e : TransferCerts.sys267_reflection_tenth_complete_te0411b_s_orig=TransferCerts.sys267_reflection_tenth_complete_te0411b_s_orig.take 11 ++ [0x100020000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 7 15 TransferCerts.sys267_reflection_tenth_complete_te0411b_s_orig := Pending.from_unit TransferCerts.sys267_reflection_tenth_complete_te0411b_s_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0411b) (d:=k_te0411b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys267_reflection_tenth_complete_te0411b_s_orig.take 11) (fuel:=15) (Wiring.same_rows prefix_te0411b (by decide +kernel)) eq h 5 0 ?_
  intro t ht
  rw [show unpackSPoly 15 0x100020000001000000000000001e=[(0,30),(32^3+32^6,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 7 0 (32^3) (32^6) (by decide) (by decide),
    unit_var _ 7 0 3 (by decide),unit_var _ 7 0 6 (by decide)]
  exact inverse_zero ht

#print axioms force_te0411b_s

theorem force_te0411b_x (h : Marked k_te0411b x) : x 1=0 := by
  have e : TransferCerts.sys268_reflection_tenth_complete_te0411b_x_orig=TransferCerts.sys268_reflection_tenth_complete_te0411b_x_orig.take 11 ++ [0x100001000001000000000000001e] := by decide +kernel
  have eq : Pending.excludes 7 15 TransferCerts.sys268_reflection_tenth_complete_te0411b_x_orig := Pending.from_unit TransferCerts.sys268_reflection_tenth_complete_te0411b_x_unit_ideal
  rw [e] at eq
  refine Wiring.guarded (p:=p_te0411b) (d:=k_te0411b) (rows:=[0,1,2,3,4,5,6,7,8,9,10])
    (raw:=TransferCerts.sys268_reflection_tenth_complete_te0411b_x_orig.take 11) (fuel:=15) (Wiring.same_rows prefix_te0411b (by decide +kernel)) eq h 1 0 ?_
  intro t ht
  rw [show unpackSPoly 15 0x100001000001000000000000001e=[(0,30),(32^2+32^6,1)] by decide +kernel]
  simp only [evalSPoly,evalMKey_zero,mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [evalMKey_add_of_le _ (by decide : 1+1≤31) 7 0 (32^2) (32^6) (by decide) (by decide),
    unit_var _ 7 0 2 (by decide),unit_var _ 7 0 6 (by decide)]
  exact inverse_zero ht

#print axioms force_te0411b_x

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
