module
public import Ch6Upper.SevenFlagHistoryInitial
public import Ch6Upper.SevenFlagHistory45Core

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

theorem flag_adjoin_old_add (V : Space ℝ) (p q : ℝ[X]) (hq : q∈V) :
    adjoin V (p+q)=adjoin V p := by
  rw [adjoin_sub (p+q) hq,add_sub_cancel_right]

theorem flagC_mul_mem (V : Space ℝ) (a : ℝ) {p : ℝ[X]} (hp : p∈V) :
    C a*p∈V := by rw [←smul_eq_C_mul]; exact V.smul_mem a hp

theorem actual_flag_empty {V : Space ℝ} {s : State} (h : ActualTrail V s)
    (he : s.path=[]) : V=inputs ℝ := by
  cases h with
  | start => rfl
  | step old data => simp only [addEdge,List.append_eq_nil_iff,List.cons_ne_nil, and_false] at he

theorem actual_flag_first {V : Space ℝ} {s : State} (h : ActualTrail V s)
    (he : s.path=[(1,1,2)]) : V=V1Flag := by
  obtain ⟨W,r,f,g,v,u,hW,hr,hd,hf,hg,_,hV⟩ := h.peel_last (pr:=[]) (a:=1) (b:=1) (z:=2) (by simpa using he)
  rw [hV,actual_flag_empty hW hr,actual_clean_degree_one hd.left hf,
    actual_clean_degree_one hd.right hg]
  simp only [V1Flag,pow_two]

theorem actual_flag_second {V : Space ℝ} {s : State} (h : ActualTrail V s)
    (he : s.path=[(1,1,2),(2,2,4)]) : ∃ t, V=V2Flag t := by
  obtain ⟨W,r,f,g,v,u,hW,hr,hd,hf,hg,_,hV⟩ := h.peel_last
    (pr:=[(1,1,2)]) (a:=2) (b:=2) (z:=4) (by simpa using he)
  have hW1 := actual_flag_first hW hr
  have hl : Clean V1Flag f := hW1 ▸ hd.left
  have hh : Clean V1Flag g := hW1 ▸ hd.right
  obtain ⟨a,ha⟩ := V1Flag_clean_two hl hf
  obtain ⟨b,hb⟩ := V1Flag_clean_two hh hg
  refine ⟨a+b,?_⟩
  rw [hV,hW1,ha,hb,flagQ_actual_reduction]
  exact flag_adjoin_old_add V1Flag _ _ (flagC_mul_mem _ _ (new_mem (inputs ℝ) (X^2)))

theorem actual_flag_third {V : Space ℝ} {s : State} (h : ActualTrail V s)
    (he : s.path=[(1,1,2),(2,2,4),(4,4,8)]) :
    ∃ t a b c, V=V3Flag t a b c := by
  obtain ⟨W,r,f,g,v,u,hW,hr,hd,hf,hg,_,hV⟩ := h.peel_last
    (pr:=[(1,1,2),(2,2,4)]) (a:=4) (b:=4) (z:=8) (by simpa using he)
  obtain ⟨t,hW2⟩ := actual_flag_second hW hr
  have hl : Clean (V2Flag t) f := hW2 ▸ hd.left
  have hh : Clean (V2Flag t) g := hW2 ▸ hd.right
  obtain ⟨a,b,ha⟩ := V2Flag_clean_four t hl hf
  obtain ⟨c,d,hb⟩ := V2Flag_clean_four t hh hg
  refine ⟨t,t^2+a+c,t*(a+c)+b+d,a*d+c*b-t*(a*c+t*(b+d)),?_⟩
  rw [hV,hW2,ha,hb,flagR_actual_reduction]
  have hq : QFlag t∈V2Flag t := new_mem V1Flag (QFlag t)
  have hx : X^2∈V2Flag t := old_mem (new_mem (inputs ℝ) (X^2))
  rw [V3Flag,flag_adjoin_old_add _ _ _ (flagC_mul_mem _ _ hx),
    flag_adjoin_old_add _ _ _ (flagC_mul_mem _ _ hq)]

#print axioms actual_flag_first
#print axioms actual_flag_second
#print axioms actual_flag_third
end
end MF25.SevenFlag
