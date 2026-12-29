module

public import RankCompetition.TR05.JetTerminalNetData

/-!
Summing the bills over all receivers, with the primary rectangles charged to their sources.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

variable {I : Type} [Fintype I] {D : Net I} {a b r : ℕ}

private theorem primary_sum (H : D.Valid a b r) :
    (∑ i, (a-D.n (D.f i)-1)*(∑ s ∈ D.F i, D.n s)) =
      ∑ s, D.n s * D.cost a s := by
  calc
    _ = ∑ i, ∑ s, if s ∈ D.F i then (a-D.n (D.f i)-1)*D.n s else 0 := by
      simp only [mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      let f (j : I) := if j ∈ D.F s then (a-D.n j-1)*D.n s else 0
      calc
        _ = ∑ i, f (D.f i) := by
          refine sum_congr rfl fun i _ => ?_
          unfold f
          simp only [H.recv i s]
        _ = ∑ j, f j := Equiv.sum_comp D.f f
        _ = _ := by
          unfold f cost
          rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,mul_comm]

private theorem row_charge (H : D.Valid a b r) (hab : a ≤ b) (i : I) :
    a*b-(a-D.n i)*(b-D.n i) + D.n i * D.cost a i + (D.n i * D.rem a i + 1) =
      D.n i * (a+b-3) + D.n i + D.n i + 1 := by
  have hn := (H.small i).le
  have hp := H.pos i
  have hs := H.small i
  have he : D.cost a i + D.rem a i + 1 = D.n i := by
    have ht := H.active i
    unfold rem at ht ⊢
    omega
  have h : (a-D.n i)*(b-D.n i) ≤ a*b :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h₁ := congrArg (fun v => v*(b-D.n i)) (Nat.add_sub_of_le hn)
  have h₂ := congrArg (fun v => a*v) (Nat.add_sub_of_le (hn.trans hab))
  have h₃ := congrArg (fun v => D.n i*v) (Nat.add_sub_of_le (hn.trans hab))
  have h₄ := congrArg (fun v => D.n i*v) (show a+b-3+3 = a+b by omega)
  nlinarith only [h₁,h₂,h₃,h₄,Nat.sub_add_cancel h,congrArg (fun v => D.n i*v) he]

theorem Valid.sum_bill (H : D.Valid a b r) (hab : a ≤ b) :
    (∑ i, D.bill a b i) = r*(Fintype.card I + (a+b-3)) + Fintype.card I := by
  let axes (j : I) := a*b-(a-D.n j)*(b-D.n j)
  have hx (i : I) :
      D.bill a b i + D.n i + D.n (D.f i) =
        axes (D.f i) + (a-D.n (D.f i)-1)*(∑ s ∈ D.F i, D.n s) +
          (D.n i * D.rem a i + 1) + r := by
    have hk := sum_add_sum_compl (D.keep i) D.n
    have hw : (∑ s ∈ D.keep i, D.n s) =
        D.n i + (D.n (D.f i) + ∑ s ∈ D.F i, D.n s) := by
      rw [keep,sum_insert (by simp [H.own i,Ne.symm (H.diff i)]),sum_insert (H.other i)]
    rw [H.count,hw] at hk
    have ht := H.small (D.f i)
    have hd : a-D.n (D.f i)-1+1 = a-D.n (D.f i) := by omega
    have hm := congrArg (fun v => v*(∑ s ∈ D.F i, D.n s)) hd
    rw [add_mul,one_mul] at hm
    dsimp only [axes,bill,baseCost]
    omega
  have he := sum_congr (s₁:=univ) rfl (fun i _ => hx i)
  have ho : (∑ i, axes (D.f i)) = ∑ i, axes i := Equiv.sum_comp D.f axes
  have hn : (∑ i, D.n (D.f i)) = ∑ i, D.n i := Equiv.sum_comp D.f D.n
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at he
  rw [ho,hn,primary_sum H,H.count] at he
  have ht := sum_congr (s₁:=univ) rfl (fun i _ => row_charge H hab i)
  simp only [sum_add_distrib,← sum_mul,H.count,sum_const,card_univ,smul_eq_mul,mul_one] at ht
  unfold axes at he
  rw [mul_add,mul_comm r (Fintype.card I)]
  omega

end RankCompetition.TR05.Jet.Terminal.Net
