import BReflection.NinthRFData
import ABCArchive.ReflectionNinthAxis31
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
theorem rf_init_filter_0 : (rfTerms 0).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 0)=[⟨(54:ℤ),![0,0,0,1,0,0,0,0,0]⟩,⟨(-3240:ℤ),![1,1,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_0 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 0 q = 81*((11:K) * q 3 + (22:K) * q 0 * q 1)+31*((-27:K) * q 3 + (-162:K) * q 0 * q 1) := by
  unfold rfInit
  rw [rf_init_filter_0]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rf_init_filter_1 : (rfTerms 1).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 1)=[⟨(81:ℤ),![0,0,0,0,0,0,1,0,0]⟩,⟨(162:ℤ),![0,2,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_1 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 1 q = 81*((1:K) * q 6 + (2:K) * q 1^2)+31*(0) := by
  unfold rfInit
  rw [rf_init_filter_1]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rf_init_filter_2 : (rfTerms 2).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 2)=[⟨(-81:ℤ),![0,0,0,0,1,0,0,0,0]⟩,⟨(135:ℤ),![0,0,2,0,0,0,0,0,0]⟩,⟨(-3240:ℤ),![0,3,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_2 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 2 q = 81*((30:K) * q 4 + (12:K) * q 2^2 + (22:K) * q 1^3)+31*((-81:K) * q 4 + (-27:K) * q 2^2 + (-162:K) * q 1^3) := by
  unfold rfInit
  rw [rf_init_filter_2]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rf_init_filter_3 : (rfTerms 3).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 3)=[⟨(243:ℤ),![0,0,0,0,0,0,1,0,0]⟩,⟨(-2754:ℤ),![0,2,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_3 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 3 q = 81*((3:K) * q 6 + (28:K) * q 1^2)+31*((-162:K) * q 1^2) := by
  unfold rfInit
  rw [rf_init_filter_3]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rf_init_filter_4 : (rfTerms 4).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 4)=[⟨(162:ℤ),![0,0,0,0,0,0,0,0,1]⟩,⟨(-15:ℤ),![0,0,2,0,0,0,0,0,0]⟩,⟨(1080:ℤ),![0,3,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_4 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 4 q = 81*((2:K) * q 8 + (9:K) * q 2^2 + (3:K) * q 1^3)+31*((-24:K) * q 2^2 + (27:K) * q 1^3) := by
  unfold rfInit
  rw [rf_init_filter_4]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rf_init_filter_5 : (rfTerms 5).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 5)=[⟨(-81:ℤ),![0,0,0,0,0,2,0,0,0]⟩,⟨(-15:ℤ),![0,1,2,0,0,0,0,0,0]⟩,⟨(-162:ℤ),![0,2,0,0,0,1,0,0,0]⟩,⟨(189:ℤ),![0,4,0,0,0,0,0,0,0]⟩,⟨(81:ℤ),![1,0,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_5 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 5 q = 81*((30:K) * q 5^2 + (9:K) * q 1 * q 2^2 + (29:K) * q 1^2 * q 5 + (23:K) * q 1^4 + (1:K) * q 0)+31*((-81:K) * q 5^2 + (-24:K) * q 1 * q 2^2 + (-81:K) * q 1^2 * q 5 + (-54:K) * q 1^4) := by
  unfold rfInit
  rw [rf_init_filter_5]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rf_init_filter_6 : (rfTerms 6).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 6)=[⟨(162:ℤ),![0,0,0,0,0,0,0,1,0]⟩,⟨(-27:ℤ),![0,0,2,0,0,0,0,0,0]⟩,⟨(324:ℤ),![0,3,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_6 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 6 q = 81*((2:K) * q 7 + (10:K) * q 2^2 + (4:K) * q 1^3)+31*((-27:K) * q 2^2) := by
  unfold rfInit
  rw [rf_init_filter_6]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rf_init_filter_7 : (rfTerms 7).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 7)=[⟨(-162:ℤ),![0,0,0,0,0,1,0,0,0]⟩,⟨(-162:ℤ),![0,2,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_7 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 7 q = 81*((29:K) * q 5 + (29:K) * q 1^2)+31*((-81:K) * q 5 + (-81:K) * q 1^2) := by
  unfold rfInit
  rw [rf_init_filter_7]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rf_init_filter_10 : (rfTerms 10).filter (fun t=>weightedNatDegree rfWeight t.e=rfMin 10)=[⟨(-108:ℤ),![0,0,0,0,0,0,0,1,0]⟩,⟨(3:ℤ),![0,0,2,0,0,0,0,0,0]⟩,⟨(-486:ℤ),![0,1,0,0,0,1,0,0,0]⟩,⟨(378:ℤ),![0,3,0,0,0,0,0,0,0]⟩] := by decide
theorem rf_init_axis_10 {K : Type*} [CommRing K] (q : Fin 9→K) : rfInit 10 q = 81*((9:K) * q 7 + (23:K) * q 2^2 + (25:K) * q 1 * q 5 + (15:K) * q 1^3)+31*((-27:K) * q 7 + (-60:K) * q 2^2 + (-81:K) * q 1 * q 5 + (-27:K) * q 1^3) := by
  unfold rfInit
  rw [rf_init_filter_10]
  simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
  norm_num <;> (try simp only [rfTermEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]) <;> norm_num <;> ring
theorem rfInit_mod_axis {K : Type*} [Field K] [CharP K 31] (q : Fin 9→K) (hz : ∀ j,rfInit j q=0) : ∀ i,q i=0 := by
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have h81 : (81:K)≠0 := by
    intro hh
    have hz1 : (1:K)=0 := by linear_combination 18*hh -47*hp
    exact one_ne_zero hz1

  have e0 : (11:K) * q 3 + (22:K) * q 0 * q 1=0 := by
    have h:=rf_init_axis_0 q
    rw [hz 0,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  have e1 : (1:K) * q 6 + (2:K) * q 1^2=0 := by
    have h:=rf_init_axis_1 q
    rw [hz 1,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  have e2 : (30:K) * q 4 + (12:K) * q 2^2 + (22:K) * q 1^3=0 := by
    have h:=rf_init_axis_2 q
    rw [hz 2,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  have e3 : (3:K) * q 6 + (28:K) * q 1^2=0 := by
    have h:=rf_init_axis_3 q
    rw [hz 3,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  have e4 : (2:K) * q 8 + (9:K) * q 2^2 + (3:K) * q 1^3=0 := by
    have h:=rf_init_axis_4 q
    rw [hz 4,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  have e5 : (30:K) * q 5^2 + (9:K) * q 1 * q 2^2 + (29:K) * q 1^2 * q 5 + (23:K) * q 1^4 + (1:K) * q 0=0 := by
    have h:=rf_init_axis_5 q
    rw [hz 5,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  have e6 : (2:K) * q 7 + (10:K) * q 2^2 + (4:K) * q 1^3=0 := by
    have h:=rf_init_axis_6 q
    rw [hz 6,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  have e7 : (29:K) * q 5 + (29:K) * q 1^2=0 := by
    have h:=rf_init_axis_7 q
    rw [hz 7,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  have e10 : (9:K) * q 7 + (23:K) * q 2^2 + (25:K) * q 1 * q 5 + (15:K) * q 1^3=0 := by
    have h:=rf_init_axis_10 q
    rw [hz 10,hp,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h81
  obtain ⟨hd,hu,hx,hs,ht,hc,hf,hh,hv⟩:=MF25.ReflectionNinthAxis31.axis_zero
    (d:=q 1) (u:=q 6) (x:=q 4) (s:=q 8) (t:=q 5) (c:=q 7) (f:=q 2) (h:=q 0) (v:=q 3)
    (by linear_combination e0) (by linear_combination e1) (by linear_combination e2)
    (by linear_combination e3) (by linear_combination e4) (by linear_combination e5)
    (by linear_combination e6) (by linear_combination e7) (by linear_combination e10)
  intro i; fin_cases i <;> first | exact hh | exact hd | exact hf | exact hv | exact hx | exact ht | exact hu | exact hc | exact hs
#print axioms rfInit_mod_axis
end
end MultiplicationBudget.BReflection.Ninth
