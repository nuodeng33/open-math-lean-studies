import BRowSection
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1000000

structure SectionOK (Y : R[X]) (w : RowInput R) (T : R[X]) : Prop where
  cent : Centered T 12
  a : T.coeff 10=w.a
  b : T.coeff 9=w.b
  d : T.coeff 8=w.d
  z4 : T.coeff 4=0
  z0 : T.coeff 0=0
  L7 : (lOf Y T).coeff 7=0
  L6 : (lOf Y T).coeff 6=w.f
  L5 : (lOf Y T).coeff 5=w.g
  P11 : (pOf Y T).coeff 11=w.x*hOf Y T
  P10 : (pOf Y T).coeff 10=0
  P9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*w.x*hOf Y T

lemma sectionT_ok {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    SectionOK Y w (sectionT Y w) := by
  obtain ⟨h10,h9,h8,h4,h0⟩:=sectionT_high Y w
  obtain ⟨h7,h6,h5,h11,hP10,hP9⟩:=sectionT_rows hy w
  exact ⟨section_center Y w,h10,h9,h8,h4,h0,h7,h6,h5,h11,hP10,hP9⟩

omit [Nontrivial R] in
lemma two_mul_eq_zero {v : R} (h : 2*v=0) : v=0 := by
  have hh := two_half v
  have h1 := congrArg half h
  unfold half at hh h1
  rw [mul_zero] at h1
  linear_combination h1-hh

omit [Nontrivial R] in
lemma three_mul_eq_zero {v : R} (h : 3*v=0) : v=0 := by
  have hh := three_third v
  have h1 := congrArg third h
  unfold third at hh h1
  rw [mul_zero] at h1
  linear_combination h1-hh

/-- Uniqueness is over the whole rational algebra, not just its closed
points or a field. Therefore nilpotent-valued solutions are preserved. -/
theorem section_unique {Y T T' : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (ht : SectionOK Y w T) (ht' : SectionOK Y w T') : T'=T := by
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
    have hw:=w_diff_eq hy ht.cent heBound hk
    rw [hsum] at hv hw
    have hh : hOf Y T'=hOf Y T := by simp only [hOf,hv,hw]
    have hp:=p_diff_coeff hy ht.cent heBound hlow
    rw [hsum] at hp
    have hP : (pOf Y T').coeff (8+k)=(pOf Y T).coeff (8+k) := by
      have h : k=1∨k=2∨k=3 := by omega
      rcases h with h|h|h
      · rw [h,show 8+1=9 by decide,ht'.P9,ht.P9,hv,hh]
      · rw [h,show 8+2=10 by decide,ht'.P10,ht.P10]
      · rw [h,show 8+3=11 by decide,ht'.P11,ht.P11,hh]
    apply htop
    apply two_mul_eq_zero
    linear_combination hp-hP

theorem section_agrees {Y T : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (ht : SectionOK Y w T) : sectionT Y w=T :=
  section_unique hy w ht (sectionT_ok hy w)

#print axioms section_unique
end
end MultiplicationBudget.BRowBridge
