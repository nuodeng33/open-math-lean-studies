module
public import Ch6Upper.SevenFlagHistoryMiddle
public import Ch6Upper.SevenFlagHistoryDifference

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

structure FlagPrefix where
  t : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  y : ℝ
  z : ℝ

def FlagPrefix.Q (p : FlagPrefix) := QFlag p.t
def FlagPrefix.R (p : FlagPrefix) := RFlag p.t p.a p.b p.c
def FlagPrefix.H (p : FlagPrefix) := HFlag p.t p.a p.b p.c p.u p.v p.w p.y p.z
def FlagPrefix.W (p : FlagPrefix) := V4Flag p.t p.a p.b p.c p.u p.v p.w p.y p.z

def FlagPrefix.Factor (p : FlagPrefix) (u : Fin 4 → ℝ) : ℝ[X] :=
  p.H+C (u 0)*X+C (u 1)*X^2+C (u 2)*p.Q+C (u 3)*p.R

def FlagPrefix.B (p : FlagPrefix) (u v : Fin 4 → ℝ) : ℝ[X] := p.Factor u*p.Factor v

theorem FlagPrefix.W_degree (p : FlagPrefix) (hH : p.H.natDegree=12)
    (q : ℝ[X]) (hq : q∈p.W) : q.natDegree≤12 := by
  obtain ⟨w,hw,a,rfl⟩ := split_mem hq
  rw [smul_eq_C_mul]
  exact natDegree_add_le_of_degree_le ((V3Flag_degree p.t p.a p.b p.c w hw).trans (by decide))
    ((natDegree_C_mul_le a p.H).trans hH.le)

theorem FlagPrefix.H_zero (p : FlagPrefix) : p.H.coeff 0=0 := by
  simp [FlagPrefix.H,HFlag,QFlag,RFlag,coeff_X_pow,coeff_X]

theorem FlagPrefix.clean_twelve (p : FlagPrefix) (hH : p.H.Monic)
    (hdH : p.H.natDegree=12) {f : ℝ[X]} (hf : Clean p.W f) (hd : f.natDegree=12) :
    ∃ u : Fin 4→ℝ, f=p.Factor u := by
  obtain ⟨q,hq,he⟩ := monic_head_of_extension (V:=V3Flag p.t p.a p.b p.c) (q:=p.H)
    (fun q hq=> (V3Flag_degree p.t p.a p.b p.c q hq).trans_lt (by rw [hdH];decide))
    hf.mem hH hf.normal (hd.trans hdH.symm)
  obtain ⟨a,b,c,d,e,hq'⟩ := V3Flag_lower p.t p.a p.b p.c q hq
  have h0 := hf.zero
  rw [he,hq'] at h0
  simp [p.H_zero,QFlag,RFlag,coeff_X_pow,coeff_X] at h0
  refine ⟨![d,c,b,a],?_⟩
  rw [he,hq',h0]
  simp [FlagPrefix.Factor,FlagPrefix.Q,FlagPrefix.R]
  ring

theorem FlagPrefix.clean_twelve_after_B (p : FlagPrefix) (hH : p.H.Monic)
    (hdH : p.H.natDegree=12) {B f : ℝ[X]} (hB : B.natDegree=24)
    (hf : Clean (adjoin p.W B) f) (hd : f.natDegree=12) :
    ∃ u : Fin 4→ℝ, f=p.Factor u := by
  have hmem := lower_mem_of_monic_extension (V:=p.W) (q:=B)
    (fun q hq => (p.W_degree hdH q hq).trans_lt (by rw [hB];decide))
    hf.mem (by rw [hB,hd];decide)
  exact p.clean_twelve hH hdH ⟨hmem,hf.positive,hf.normal,hf.zero⟩ hd

theorem actual_flag_fifth {V : Space ℝ} {s : State} (h : ActualTrail V s)
    (he : s.path=[(1,1,2),(2,2,4),(4,4,8),(8,4,12),(12,12,24)]) :
    ∃ (p : FlagPrefix) (a b : Fin 4→ℝ), V=adjoin p.W (p.B a b) ∧
      p.H.Monic ∧ p.H.natDegree=12 ∧ (p.B a b).Monic ∧ (p.B a b).natDegree=24 := by
  obtain ⟨W,r,f,g,v0,u0,hW,hr,hd,hf,hg,_,hV⟩ := h.peel_last
    (pr:=[(1,1,2),(2,2,4),(4,4,8),(8,4,12)]) (a:=12) (b:=12) (z:=24) (by simpa using he)
  obtain ⟨t,a,b,c,u,v,w,y,z,hW4,hmh,hdh⟩ := actual_flag_fourth hW hr
  let p : FlagPrefix := ⟨t,a,b,c,u,v,w,y,z⟩
  change W=p.W at hW4
  change p.H.Monic at hmh
  change p.H.natDegree=12 at hdh
  obtain ⟨A,hA⟩ := p.clean_twelve hmh hdh (hW4 ▸ hd.left) hf
  obtain ⟨B,hB⟩ := p.clean_twelve hmh hdh (hW4 ▸ hd.right) hg
  have hpB : p.B A B=f*g := by rw [hA,hB];rfl
  refine ⟨p,A,B,?_,hmh,hdh,?_,?_⟩
  · rw [hV,hW4,hpB]
  · rw [hpB]; exact hd.left.normal.mul hd.right.normal
  · rw [hpB,natDegree_mul hd.left.normal.ne_zero hd.right.normal.ne_zero,hf,hg]

theorem actual_flag_sixth {V : Space ℝ} {s : State} (h : ActualTrail V s)
    (he : s.path=[(1,1,2),(2,2,4),(4,4,8),(8,4,12),(12,12,24),(12,12,20)]) :
    ∃ (p : FlagPrefix) (a b c d : Fin 4→ℝ),
      let B1 := p.B a b
      let D := p.B c d-B1
      V=adjoin (adjoin p.W D) B1 ∧ p.H.natDegree=12 ∧
      B1.Monic ∧ B1.natDegree=24 ∧ D.natDegree=20 ∧ D.coeff 20≠0 := by
  obtain ⟨W,r,f,g,v0,u0,hW,hr,hd,hf,hg,h20,hV⟩ := h.peel_last
    (pr:=[(1,1,2),(2,2,4),(4,4,8),(8,4,12),(12,12,24)])
    (a:=12) (b:=12) (z:=20) (by simpa using he)
  obtain ⟨p,a,b,hW5,hHm,hHd,hB1m,hB1d⟩ := actual_flag_fifth hW hr
  obtain ⟨c,hc⟩ := p.clean_twelve_after_B hHm hHd hB1d (hW5 ▸ hd.left) hf
  obtain ⟨d,he'⟩ := p.clean_twelve_after_B hHm hHd hB1d (hW5 ▸ hd.right) hg
  have hB2 : p.B c d=f*g := by rw [hc,he'];rfl
  have hB2m : (p.B c d).Monic := by rw [hB2];exact hd.left.normal.mul hd.right.normal
  have hB2d : (p.B c d).natDegree=24 := by
    rw [hB2,natDegree_mul hd.left.normal.ne_zero hd.right.normal.ne_zero,hf,hg]
  have hv0 : v0∈adjoin p.W (p.B a b) := hW5 ▸ hd.correction
  have hres : (p.B c d-v0).natDegree=20 := by rw [hB2];exact h20
  obtain ⟨hD,hLam⟩ := actual_flag_difference_degree (p.W_degree hHd) hB1m hB2m hB1d hB2d hv0 hres
  refine ⟨p,a,b,c,d,?_,hHd,hB1m,hB1d,hD,hLam⟩
  rw [hV,hW5,←hB2,flag_adjoin_difference]

#print axioms actual_flag_fifth
#print axioms actual_flag_sixth
end
end MF25.SevenFlag
