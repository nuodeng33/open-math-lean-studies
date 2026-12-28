module
public import Ch6Upper.SevenFlagHistoryTwoProducts

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

theorem FlagPrefix.W_one (p : FlagPrefix) : (1:ℝ[X])∈p.W :=
  old_mem (old_mem (old_mem (old_mem (Submodule.subset_span (by simp)))))

theorem FlagPrefix.W_repr (p : FlagPrefix) (f : ℝ[X]) (hf : f∈p.W) :
    ∃ a : Fin 6→ℝ, f=C (a 0)+C (a 1)*X+C (a 2)*X^2+
      C (a 3)*p.Q+C (a 4)*p.R+C (a 5)*p.H := by
  obtain ⟨q,hq,u,rfl⟩ := split_mem hf
  obtain ⟨a,b,c,d,e,h⟩ := V3Flag_lower p.t p.a p.b p.c q hq
  refine ⟨![e,d,c,b,a,u],?_⟩
  simp [h,smul_eq_C_mul,FlagPrefix.Q,FlagPrefix.R,FlagPrefix.H]
  ring

theorem flag_double_extension_degree {W : Space ℝ} {D B1 q : ℝ[X]}
    (hW : ∀ v∈W,v.natDegree≤12) (hD : D.natDegree=20)
    (hB : B1.natDegree=24) (hq : q∈adjoin (adjoin W D) B1) : q.natDegree≤24 := by
  obtain ⟨v,hv,a,rfl⟩ := split_mem hq
  obtain ⟨w,hw,b,rfl⟩ := split_mem hv
  simp only [smul_eq_C_mul]
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ((hW w hw).trans (by decide))
      ((natDegree_C_mul_le b D).trans (by omega)))
    ((natDegree_C_mul_le a B1).trans hB.le)

/-- The actual final output, before packing the 45 scalar coordinates.
Both nonzero guards of the original printed normal form are discharged. -/
theorem actual_flag_terminal {V : Space ℝ} {s : State} {Y : ℝ[X]}
    (h : ActualTrail V s) (he : s.path=onlyPath) (hY : Y∈V) (hYd : Y.natDegree=44) :
    ∃ (p : FlagPrefix) (a b c d : Fin 4→ℝ) (α ρ : ℝ) (G J L : ℝ[X]),
      let B1 := p.B a b
      let D := p.B c d-B1
      α≠0 ∧ D.coeff 20≠0 ∧ G∈p.W ∧ J∈p.W ∧ L∈p.W ∧
      Y=C α*((B1+C ρ*D+G)*(D+J))+L := by
  obtain ⟨W,r,f,g,v0,u0,hW,hr,hd,hf,hg,_,hV⟩ := h.peel_last
    (pr:=[(1,1,2),(2,2,4),(4,4,8),(8,4,12),(12,12,24),(12,12,20)])
    (a:=24) (b:=20) (z:=44) (by simpa [onlyPath] using he)
  obtain ⟨p,a,b,c,d,hW6,hHd,hB1m,hB1d,hD,hLam⟩ := actual_flag_sixth hW hr
  let B1 := p.B a b
  let D := p.B c d-B1
  change W=adjoin (adjoin p.W D) B1 at hW6
  change B1.Monic at hB1m
  change B1.natDegree=24 at hB1d
  change D.natDegree=20 at hD
  change D.coeff 20≠0 at hLam
  obtain ⟨G,hG,ρ,hf'⟩ := actual_flag_final_high (p.W_degree hHd) hD hB1d hB1m
    (hW6 ▸ hd.left.mem) hd.left.normal hf
  obtain ⟨J,hJ,β,hβ,hg'⟩ := actual_flag_final_low (p.W_degree hHd) hD hB1d
    (hW6 ▸ hd.right.mem) hg
  rw [hV,hW6] at hY
  obtain ⟨v,hv,κ,hread⟩ := split_mem hY
  have hκ : κ≠0 := by
    intro hz
    rw [hread,hz,zero_smul,add_zero] at hYd
    have := flag_double_extension_degree (p.W_degree hHd) hD hB1d hv
    omega
  obtain ⟨q,hq,γ,hv'⟩ := split_mem hv
  obtain ⟨L,hL,δ,hq'⟩ := split_mem hq
  let α := κ*β
  have hα : α≠0 := mul_ne_zero hκ hβ
  have hY' : Y=C α*((B1+C ρ*D+G)*(D+J))+C γ*B1+C δ*D+L := by
    rw [hread,hv',hq',hf',hg']
    simp only [smul_eq_C_mul,α,map_mul]
    ring
  obtain ⟨G',hG',J',hJ',L',hL',he'⟩ :=
    flag_absorb_terminal_readout p.W_one B1 D G J L hG hJ hL α ρ γ δ hα
  exact ⟨p,a,b,c,d,α,ρ,G',J',L',hα,hLam,hG',hJ',hL',hY'.trans he'⟩

#print axioms actual_flag_terminal
end
end MF25.SevenFlag
