module

public import RankCompetition.TR05.JetTerminalFlexData
public import RankCompetition.TR05.JetTerminalNetCosts

/-!
Reindex the primary rectangles using the actual incoming sets. The total
charge is unchanged when a source has zero residual.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

variable {I : Type} [Fintype I] {D : Net I} {a b r : ℕ}

theorem Valid.flexible (H : D.Valid a b r) : D.Flexible a b r := by
  have hi (i : I) : D.inputs i = D.F i := by
    ext s
    simp only [inputs,mem_filter,mem_univ,true_and]
    exact (H.recv i s).symm
  refine ⟨H.count,H.fewer,H.pos,H.small,H.diff,H.own,H.other,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [Net.slots,hi]
    exact H.slots i
  · intro i
    have := H.active i
    unfold rem at this
    omega
  · intro i
    exact Or.inl (hi i).ge
  · intro i h
    exact ((H.active i).ne' h).elim
  · intro i _
    have hl : D.width a i ≤ D.low a i := by
      have := H.left i
      unfold low
      omega
    refine ⟨D.width a i,min_le_left ..,hl,H.extra i,?_,Or.inl ?_⟩
    · rw [gap,Net.slots,hi]
      exact H.capacity i
    have hw : D.width a i ≤ D.n i-D.rem a i := min_le_right ..
    unfold rem at hw ⊢
    omega
  intro i
  rw [slack,ite_eq_right (H.active i).ne',add_zero,charge,price,busy,Net.slots,hi]
  exact H.total i

private theorem inputs_sum (D : Net I) (a : ℕ) :
    (∑ i, (a-D.n (D.f i)-1)*D.slots i) = ∑ s, D.n s * D.cost a s := by
  simp only [slots,inputs,mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  let f (j : I) := if j ∈ D.F s then (a-D.n j-1)*D.n s else 0
  calc
    _ = ∑ j, f j := Equiv.sum_comp D.f f
    _ = _ := by
      unfold f cost
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,mul_comm]

private theorem own_charge (H : D.Flexible a b r) (hab : a ≤ b) (i : I) :
    a*b-(a-D.n i)*(b-D.n i) + D.n i * D.cost a i + (D.n i * D.rem a i + 1) =
      D.n i * (a+b-3) + D.n i + D.n i + 1 := by
  have hn := (H.small i).le
  have hp := H.pos i
  have hs := H.small i
  have he : D.cost a i + D.rem a i + 1 = D.n i := by
    have ht := H.stage i
    unfold rem
    omega
  have h : (a-D.n i)*(b-D.n i) ≤ a*b :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h₁ := congrArg (fun v => v*(b-D.n i)) (Nat.add_sub_of_le hn)
  have h₂ := congrArg (fun v => a*v) (Nat.add_sub_of_le (hn.trans hab))
  have h₃ := congrArg (fun v => D.n i*v) (Nat.add_sub_of_le (hn.trans hab))
  have h₄ := congrArg (fun v => D.n i*v) (show a+b-3+3 = a+b by omega)
  nlinarith only [h₁,h₂,h₃,h₄,Nat.sub_add_cancel h,congrArg (fun v => D.n i*v) he]

theorem Flexible.sum_charge (H : D.Flexible a b r) (hab : a ≤ b) :
    (∑ i, D.charge a b i) = r*(Fintype.card I + (a+b-3)) + Fintype.card I := by
  let axes (j : I) := a*b-(a-D.n j)*(b-D.n j)
  have hx (i : I) :
      D.charge a b i + D.n i + D.n (D.f i) =
        axes (D.f i) + (a-D.n (D.f i)-1)*D.slots i + (D.n i * D.rem a i + 1) + r := by
    have hk := sum_add_sum_compl (D.busy i) D.n
    have hi : i ∉ D.inputs i := by simp [inputs,H.other i]
    have hf : D.f i ∉ D.inputs i := by simp [inputs,H.own (D.f i)]
    have hw : (∑ s ∈ D.busy i, D.n s) = D.n i + (D.n (D.f i) + D.slots i) := by
      rw [busy,sum_insert (by simp [hi,Ne.symm (H.diff i)]),sum_insert hf,slots]
    rw [H.count,hw] at hk
    have ht := H.small (D.f i)
    have hd : a-D.n (D.f i)-1+1 = a-D.n (D.f i) := by omega
    have hm := congrArg (fun v => v*D.slots i) hd
    rw [add_mul,one_mul] at hm
    dsimp only [axes,charge,price]
    omega
  have he := sum_congr (s₁:=univ) rfl (fun i _ => hx i)
  have ho : (∑ i, axes (D.f i)) = ∑ i, axes i := Equiv.sum_comp D.f axes
  have hn : (∑ i, D.n (D.f i)) = ∑ i, D.n i := Equiv.sum_comp D.f D.n
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at he
  rw [ho,hn,inputs_sum,H.count] at he
  have ht := sum_congr (s₁:=univ) rfl (fun i _ => own_charge H hab i)
  simp only [sum_add_distrib,← sum_mul,H.count,sum_const,card_univ,smul_eq_mul,mul_one] at ht
  unfold axes at he
  rw [mul_add,mul_comm r (Fintype.card I)]
  omega

end RankCompetition.TR05.Jet.Terminal.Net
