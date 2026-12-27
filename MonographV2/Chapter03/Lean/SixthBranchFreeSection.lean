import SixthBranchPrefix
import BRowSectionUnique

/-! A free P₁₁ can be checked on a single candidate section. This holds
also over nonreduced rational algebras used for finite Taylor tests. -/
namespace MF25.ReflectionSixthPacket.Source
open Polynomial MultiplicationBudget MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

structure PrefixOK (Y : R[X]) (w : RowInput R) (P : R) (T : R[X]) : Prop where
  cent : Centered T 12
  a : T.coeff 10=w.a
  b : T.coeff 9=w.b
  d : T.coeff 8=w.d
  z4 : T.coeff 4=0
  z0 : T.coeff 0=0
  L7 : (lOf Y T).coeff 7=0
  L6 : (lOf Y T).coeff 6=w.f
  L5 : (lOf Y T).coeff 5=w.g
  P11 : (pOf Y T).coeff 11=P
  P10 : (pOf Y T).coeff 10=0
  P9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*P

omit [Nontrivial R] in
lemma free_high (Y : R[X]) (w : RowInput R) (P : R) :
    (prefixT Y w P).coeff 10=w.a ∧ (prefixT Y w P).coeff 9=w.b ∧ (prefixT Y w P).coeff 8=w.d ∧
    (prefixT Y w P).coeff 4=0 ∧ (prefixT Y w P).coeff 0=0 := by
  simp [prefixT,T3,T2,T1,T0,fixL,fixP,coeff_C_mul,coeff_X_pow]

lemma free_rows {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) (P : R) :
    let T:=prefixT Y w P
    (lOf Y T).coeff 7=0 ∧ (lOf Y T).coeff 6=w.f ∧ (lOf Y T).coeff 5=w.g ∧
    (pOf Y T).coeff 11=P ∧ (pOf Y T).coeff 10=0 ∧
    (pOf Y T).coeff 9=(vOf Y T).coeff 6*P := by
  dsimp only
  have h7 : (lOf Y (T1 Y w)).coeff 7=0 := fixL_exact hy (T0_center w) (by decide) (by decide) _
  have h6 : (lOf Y (T2 Y w)).coeff 6=w.f := fixL_exact hy (T1_center Y w) (by decide) (by decide) _
  have h5 : (lOf Y (T3 Y w)).coeff 5=w.g := fixL_exact hy (T2_center Y w) (by decide) (by decide) _
  let A4 := fixP Y (T3 Y w) 3 P
  let A5 := fixP Y A4 2 0
  have ht4 : Centered A4 12 := fixP_center (T3_center Y w) (by decide) _
  have ht5 : Centered A5 12 := fixP_center ht4 (by decide) _
  have h11 : (pOf Y (A4)).coeff 11=P :=
    fixP_exact hy (T3_center Y w) (by decide) _
  have h10 : (pOf Y (A5)).coeff 10=0 := fixP_exact hy (ht4) (by decide) _
  have h9 : (pOf Y (prefixT Y w P)).coeff 9=(vOf Y (T3 Y w)).coeff 6*P :=
    fixP_exact hy (ht5) (by decide) _
  have hv4 : vOf Y (A4)=vOf Y (T3 Y w) := fixP_v hy (T3_center Y w) (by decide) _
  have hv5 : vOf Y (A5)=vOf Y (A4) := fixP_v hy (ht4) (by decide) _
  have hv6 : vOf Y (prefixT Y w P)=vOf Y (A5) := fixP_v hy (ht5) (by decide) _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = (lOf Y (A5)).coeff 7 := fixP_Lkeep hy (ht5) (by decide) (by decide) _
      _ = (lOf Y (A4)).coeff 7 := fixP_Lkeep hy (ht4) (by decide) (by decide) _
      _ = (lOf Y (T3 Y w)).coeff 7 := fixP_Lkeep hy (T3_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T2 Y w)).coeff 7 := fixL_keep hy (T2_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T1 Y w)).coeff 7 := fixL_keep hy (T1_center Y w) (by decide) (by decide) _
      _ = 0 := h7
  · calc
      _ = (lOf Y (A5)).coeff 6 := fixP_Lkeep hy (ht5) (by decide) (by decide) _
      _ = (lOf Y (A4)).coeff 6 := fixP_Lkeep hy (ht4) (by decide) (by decide) _
      _ = (lOf Y (T3 Y w)).coeff 6 := fixP_Lkeep hy (T3_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T2 Y w)).coeff 6 := fixL_keep hy (T2_center Y w) (by decide) (by decide) _
      _ = _ := h6
  · calc
      _ = (lOf Y (A5)).coeff 5 := fixP_Lkeep hy (ht5) (by decide) (by decide) _
      _ = (lOf Y (A4)).coeff 5 := fixP_Lkeep hy (ht4) (by decide) (by decide) _
      _ = (lOf Y (T3 Y w)).coeff 5 := fixP_Lkeep hy (T3_center Y w) (by decide) (by decide) _
      _ = _ := h5
  · calc
      _ = (pOf Y (A5)).coeff 11 := fixP_keep hy (ht5) (by decide) (by decide) _
      _ = (pOf Y (A4)).coeff 11 := fixP_keep hy (ht4) (by decide) (by decide) _
      _ = _ := h11
  · exact (fixP_keep hy (ht5) (by decide) (by decide) _).trans h10
  · rw [hv6,hv5,hv4]
    exact h9

lemma prefix_ok {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) (P : R) :
    PrefixOK Y w P (prefixT Y w P) := by
  obtain ⟨h10,h9,h8,h4,h0⟩:=free_high Y w P
  obtain ⟨h7,h6,h5,h11,hP10,hP9⟩:=free_rows hy w P
  exact ⟨prefix_top Y w P,h10,h9,h8,h4,h0,h7,h6,h5,h11,hP10,hP9⟩

theorem prefix_unique {Y T T' : R[X]} (hy : Centered Y 32) (w : RowInput R) (P : R)
    (ht : PrefixOK Y w P T) (ht' : PrefixOK Y w P T') : T'=T := by
  classical
  by_contra H
  let E:=T'-T
  have hE : E≠0 := sub_ne_zero.mpr H
  have hsum : T+E=T' := by dsimp only [E]; ring
  let k:=E.natDegree
  have htop : E.coeff k≠0 := by exact leadingCoeff_ne_zero.mpr hE
  have hEq (j : ℕ) (hj : 7<j) : E.coeff j=0 := by
    dsimp only [E];rw [coeff_sub]
    by_cases h8 : j=8
    · rw [h8,ht'.d,ht.d,sub_self]
    by_cases h9 : j=9
    · rw [h9,ht'.b,ht.b,sub_self]
    by_cases h10 : j=10
    · rw [h10,ht'.a,ht.a,sub_self]
    by_cases h11 : j=11
    · subst j;rw [ht'.cent.prev (by decide),ht.cent.prev (by decide),sub_self]
    by_cases h12 : j=12
    · rw [h12,ht'.cent.top,ht.cent.top,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [ht'.cent.degree];omega),
        coeff_eq_zero_of_natDegree_lt (by rw [ht.cent.degree];omega),sub_self]
  have hk : k≤7 := by
    by_contra! h
    exact htop (hEq k h)
  have hk0 : k≠0 := by
    intro h
    apply htop
    rw [h,show E.coeff 0 = T'.coeff 0 - T.coeff 0 from coeff_sub _ _ _,ht'.z0,ht.z0,sub_self]
  have hk4 : k≠4 := by
    intro h
    apply htop
    rw [h,show E.coeff 4 = T'.coeff 4 - T.coeff 4 from coeff_sub _ _ _,ht'.z4,ht.z4,sub_self]
  have heBound : E.natDegree≤k := le_rfl
  by_cases hhigh : 4≤k
  · have hh:=l_diff_coeff hy ht.cent heBound hhigh hk
    rw [hsum] at hh
    have hl : (lOf Y T').coeff k=(lOf Y T).coeff k := by
      have h : k=5∨k=6∨k=7 := by omega
      rcases h with h|h|h
      · rw [h,ht'.L5,ht.L5]
      · rw [h,ht'.L6,ht.L6]
      · rw [h,ht'.L7,ht.L7]
    apply htop
    apply three_mul_eq_zero
    linear_combination hl-hh
  · have hlow : k<4 := by omega
    have hv:=v_diff_zero hy ht.cent heBound hlow
    rw [hsum] at hv
    have hp:=p_diff_coeff hy ht.cent heBound hlow
    rw [hsum] at hp
    have hP : (pOf Y T').coeff (8+k)=(pOf Y T).coeff (8+k) := by
      have h : k=1∨k=2∨k=3 := by omega
      rcases h with h|h|h
      · rw [h,show 8+1=9 by decide,ht'.P9,ht.P9,hv]
      · rw [h,show 8+2=10 by decide,ht'.P10,ht.P10]
      · rw [h,show 8+3=11 by decide,ht'.P11,ht.P11]
    apply htop
    apply two_mul_eq_zero
    linear_combination hp-hP

theorem free_eq {Y T : R[X]} (hy : Centered Y 32) (w : RowInput R) (P : R)
    (ht : PrefixOK Y w P T) : prefixT Y w P=T :=
  prefix_unique hy w P ht (prefix_ok hy w P)

#print axioms free_rows
#print axioms prefix_ok
#print axioms prefix_unique
#print axioms free_eq
end
end MF25.ReflectionSixthPacket.Source
