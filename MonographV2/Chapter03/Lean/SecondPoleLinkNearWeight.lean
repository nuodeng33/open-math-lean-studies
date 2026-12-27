import SecondPoleLinkNearGrade
import SecondPoleLinkTenEstimate

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem near_cross (a b f g s r : F) (A B : Γ)
    (ha : v a≤A) (hb : v b≤B) (hf : v f≤A) (hg : v g≤B)
    (hs : v s≤A) (hr : v r≤B)
    (he : v s*v r<A*B)
    (h₁ : v s<A → v a<A ∧ v f<A) (h₂ : v r<B → v b<B ∧ v g<B) :
    v (a*b)<A*B ∧ v (a*g+b*f)<A*B ∧ v (a*r+b*s)<A*B ∧ v (f*r+g*s)<A*B := by
  have hA := pos_of_mul_pos_left (zero_le.trans_lt he) zero_le
  have hB := pos_of_mul_pos_right (zero_le.trans_lt he) zero_le
  rcases near_opposite v s r A B hs hr he with h|h
  · obtain ⟨ha',hf'⟩ := h₁ h
    have aux (x y : F) (hx : v x<A) (hy : v y≤B) : v (x*y)<A*B := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt (mul_lt_mul_of_pos_right hx hB)
    rw [mul_comm b f,mul_comm b s,mul_comm g s]
    exact ⟨aux _ _ ha' hb,v.map_add_lt (aux _ _ ha' hg) (aux _ _ hf' hb),
      v.map_add_lt (aux _ _ ha' hr) (aux _ _ h hb),
      v.map_add_lt (aux _ _ hf' hr) (aux _ _ h hg)⟩
  obtain ⟨hb',hg'⟩ := h₂ h
  have aux (x y : F) (hx : v x≤A) (hy : v y<B) : v (x*y)<A*B := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (mul_lt_mul_of_pos_left hy hA)
  rw [mul_comm b f,mul_comm b s,mul_comm g s]
  exact ⟨aux _ _ ha hb',v.map_add_lt (aux _ _ ha hg') (aux _ _ hf hb'),
    v.map_add_lt (aux _ _ ha h) (aux _ _ hs hb'),
    v.map_add_lt (aux _ _ hf h) (aux _ _ hs hg')⟩

theorem near_weight_forms (s r X Y U R S J e W : DualNumber F) (M : Γ)
    (hs : s.snd=0) (hr : r.fst=0)
    (hs' : v s.fst<1) (hr' : v s.fst*v r.snd<M)
    (hx : v X.snd≤M) (hy : v Y.fst≤1)
    (hu : v U.snd<M) (hv : v R.snd<M) (hw : v S.snd<M)
    (hj : v J.snd≤M) (he : v e.snd≤M) (hW : v W.snd≤M) :
    v (-3*U-8*S+(s^2*X+s*r*Y)).snd<M ∧ v (-2*R).snd<M ∧
      v (-9*R-32*s*r).snd<M ∧ v (-8*J+16*e-6*U+2*W).snd≤M := by
  have hlt := zero_le.trans_lt hr'
  have num (n : ℕ) (x : F) : v ((n:F)*x)≤v x := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le (smallNumber v n)
  have hQ : v (s.fst^2*X.snd+s.fst*r.snd*Y.fst)<M := by
    apply v.map_add_lt
    · rw [map_mul,pow_two,map_mul]
      have hss := (mul_le_of_le_one_left zero_le hs'.le).trans_lt hs'
      exact (mul_le_mul_of_nonneg_left hx zero_le).trans_lt (mul_lt_of_lt_one_left hlt hss)
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le hy).trans_lt hr'
  have s₁ : (-3*U-8*S+(s^2*X+s*r*Y)).snd=
      -(3*U.snd)-8*S.snd+(s.fst^2*X.snd+s.fst*r.snd*Y.fst) := by
    rw [pow_two,pow_two]
    change (-3)*U.snd+(-0)*U.fst-(8*S.snd+0*S.fst)+
      ((s.fst*s.fst)*X.snd+(s.fst*s.snd+s.snd*s.fst)*X.fst+
      (s.fst*r.fst*Y.snd+(s.fst*r.snd+s.snd*r.fst)*Y.fst))=_
    rw [hs,hr]
    ring
  have s₂ : (-2*R).snd= -(2*R.snd) := by
    change -2*R.snd+(-0)*R.fst=_
    ring
  have s₃ : (-9*R-32*s*r).snd= -(9*R.snd)-32*(s.fst*r.snd) := by
    change -9*R.snd+(-0)*R.fst-(32*s.fst*r.snd+(32*s.snd+0*s.fst)*r.fst)=_
    rw [hr]
    ring
  have s₄ : (-8*J+16*e-6*U+2*W).snd= -(8*J.snd)+16*e.snd-6*U.snd+2*W.snd := by
    change -8*J.snd+(-0)*J.fst+(16*e.snd+0*e.fst)-(6*U.snd+0*U.fst)+(2*W.snd+0*W.fst)=_
    ring
  rw [s₁,s₂,s₃,s₄]
  refine ⟨v.map_add_lt (v.map_sub_lt ?_ ((num 8 _).trans_lt hw)) hQ,?_,v.map_sub_lt ?_ ?_,
    v.map_add_le (v.map_sub_le (v.map_add_le ?_ ((num 16 _).trans he))
      ((num 6 _).trans hu.le)) ((num 2 _).trans hW)⟩
  · rw [v.map_neg];exact (num 3 _).trans_lt hu
  · rw [v.map_neg];exact (num 2 _).trans_lt hv
  · rw [v.map_neg];exact (num 9 _).trans_lt hv
  · exact (num 32 _).trans_lt (by rw [map_mul];exact hr')
  rw [v.map_neg]
  exact (num 8 _).trans hj

#print axioms near_cross
#print axioms near_weight_forms
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
