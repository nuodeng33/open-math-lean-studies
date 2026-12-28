module
public import Ch6Upper.SevenFlagHistoryThree

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

theorem V2Flag_lower (t : ℝ) (p : ℝ[X]) (hp : p∈V2Flag t) :
    ∃ a b c d : ℝ, p=C a*QFlag t+C b*X^2+C c*X+C d := by
  obtain ⟨q,hq,a,rfl⟩ := split_mem hp
  obtain ⟨b,c,d,he⟩ := V1Flag_lower q hq
  exact ⟨a,b,c,d,by rw [he,smul_eq_C_mul];ring⟩

theorem V2Flag_degree (t : ℝ) (p : ℝ[X]) (hp : p∈V2Flag t) :
    p.natDegree≤4 := by
  obtain ⟨q,hq,a,rfl⟩ := split_mem hp
  rw [smul_eq_C_mul]
  exact natDegree_add_le_of_degree_le ((V1Flag_degree q hq).trans (by decide))
    ((natDegree_C_mul_le a (QFlag t)).trans (flagQ_degree t).le)

theorem flagR_monic (t a b c : ℝ) : (RFlag t a b c).Monic := by
  unfold RFlag
  simp only [add_assoc]
  apply monic_X_pow_add
  compute_degree!

theorem flagR_degree (t a b c : ℝ) : (RFlag t a b c).natDegree=8 := by
  unfold RFlag
  simp only [add_assoc]
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · compute_degree!

theorem V3Flag_lower (t a b c : ℝ) (p : ℝ[X]) (hp : p∈V3Flag t a b c) :
    ∃ u v w y z : ℝ, p=C u*RFlag t a b c+C v*QFlag t+C w*X^2+C y*X+C z := by
  obtain ⟨q,hq,u,rfl⟩ := split_mem hp
  obtain ⟨v,w,y,z,he⟩ := V2Flag_lower t q hq
  exact ⟨u,v,w,y,z,by rw [he,smul_eq_C_mul];ring⟩

theorem V3Flag_degree (t a b c : ℝ) (p : ℝ[X]) (hp : p∈V3Flag t a b c) :
    p.natDegree≤8 := by
  obtain ⟨q,hq,u,rfl⟩ := split_mem hp
  rw [smul_eq_C_mul]
  exact natDegree_add_le_of_degree_le ((V2Flag_degree t q hq).trans (by decide))
    ((natDegree_C_mul_le u (RFlag t a b c)).trans (flagR_degree t a b c).le)

theorem V3Flag_clean_eight (t a b c : ℝ) {p : ℝ[X]}
    (hp : Clean (V3Flag t a b c) p) (hd : p.natDegree=8) :
    ∃ u v w : ℝ, p=RFlag t a b c+C u*QFlag t+C v*X^2+C w*X := by
  obtain ⟨q,hq,he⟩ := monic_head_of_extension (V:=V2Flag t) (q:=RFlag t a b c)
    (fun q hq=> (V2Flag_degree t q hq).trans_lt (by rw [flagR_degree];decide))
    hp.mem (flagR_monic t a b c) hp.normal (hd.trans (flagR_degree t a b c).symm)
  obtain ⟨u,v,w,z,hz⟩ := V2Flag_lower t q hq
  have h0 := hp.zero
  rw [he,hz] at h0
  simp [QFlag,RFlag,coeff_X_pow,coeff_X] at h0
  exact ⟨u,v,w,by rw [he,hz,h0,map_zero,add_zero];ring⟩

theorem V3Flag_clean_four (t a b c : ℝ) {p : ℝ[X]}
    (hp : Clean (V3Flag t a b c) p) (hd : p.natDegree=4) :
    ∃ u v : ℝ, p=QFlag t+C u*X^2+C v*X := by
  have hm := lower_mem_of_monic_extension (V:=V2Flag t) (q:=RFlag t a b c)
    (fun q hq=> (V2Flag_degree t q hq).trans_lt (by rw [flagR_degree];decide))
    hp.mem (by rw [flagR_degree,hd];decide)
  exact V2Flag_clean_four t ⟨hm,hp.positive,hp.normal,hp.zero⟩ hd

/-- The five actual fourth-gate factor coordinates, in the same order
as the free coefficients of the printed H formula. -/
def HFlag (t a b c u v w y z : ℝ) : ℝ[X] :=
  (RFlag t a b c+C u*QFlag t+C v*X^2+C w*X)*(QFlag t+C y*X^2+C z*X)

def V4Flag (t a b c u v w y z : ℝ) : Space ℝ :=
  adjoin (V3Flag t a b c) (HFlag t a b c u v w y z)

theorem actual_flag_fourth {V : Space ℝ} {s : State} (h : ActualTrail V s)
    (he : s.path=[(1,1,2),(2,2,4),(4,4,8),(8,4,12)]) :
    ∃ t a b c u v w y z, V=V4Flag t a b c u v w y z ∧
      (HFlag t a b c u v w y z).Monic ∧ (HFlag t a b c u v w y z).natDegree=12 := by
  obtain ⟨W,r,f,g,v0,u0,hW,hr,hd,hf,hg,_,hV⟩ := h.peel_last
    (pr:=[(1,1,2),(2,2,4),(4,4,8)]) (a:=8) (b:=4) (z:=12) (by simpa using he)
  obtain ⟨t,a,b,c,hW3⟩ := actual_flag_third hW hr
  obtain ⟨u,v,w,ha⟩ := V3Flag_clean_eight t a b c (hW3 ▸ hd.left) hf
  obtain ⟨y,z,hb⟩ := V3Flag_clean_four t a b c (hW3 ▸ hd.right) hg
  have hH : HFlag t a b c u v w y z=f*g := by rw [ha,hb];rfl
  refine ⟨t,a,b,c,u,v,w,y,z,?_,?_,?_⟩
  · rw [V4Flag,hV,hW3,hH]
  · rw [hH]; exact hd.left.normal.mul hd.right.normal
  · rw [hH,natDegree_mul hd.left.normal.ne_zero hd.right.normal.ne_zero,hf,hg]

#print axioms actual_flag_fourth
#print axioms V3Flag_clean_eight
#print axioms V3Flag_clean_four
end
end MF25.SevenFlag
