module

public import RankCompetition.TR05.JetTerminalNetLastProjection

/-!
Each row pays for its incoming primary rectangles, the residual columns,
and the remaining passive lists in the same capacity inequality.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Window

variable {A B C r G H M R p u : ℕ}

theorem row {I : Type} [Fintype I] (D : Net I) (i : I)
    (Q : Bounds A B C r G) (hg : 1 ≤ G)
    (hc : ∑ j, D.n j = r) (hf : (D.F i).card = G)
    (ho : i ∉ D.F i) (ht : D.f i ∉ D.F i) (hd : D.f i ≠ i)
    (hs : D.n i + D.n (D.f i) + (∑ j ∈ D.F i, D.n j) = Q.R)
    (hw : ∀ j, Q.u+2 ≤ B-D.n j) (hn : ∀ j k, D.n j ≤ D.n k+1)
    (ha : 2 ≤ G ∨ (∀ j k, D.n j=D.n k) ∨ (D.n i ≤ Q.M ∧ 0 < Q.u))
    (hp : (B-D.n (D.f i))*Q.p+Q.M < D.n i*(Q.u+1)+(B-D.n (D.f i))*Q.M) :
    Last.Row D i B C := by
  let k := B-D.n (D.f i)
  have hk : Q.u+2 ≤ k := hw _
  have hb (j) : D.n j + 2 ≤ B := by have := hw j; omega
  have hsum := cost_sum D i hb hf
  have hrem := Q.remainder
  have h₁ : D.n i = D.rem B i + D.cost B i+1 := by
    unfold Net.rem
    unfold k at hk
    omega
  have h₂ : k = D.rem B i + Q.u + 1 := by unfold k; omega
  have hview := projection D i hg hf hb hn h₁ ha
  have hpay : k*Q.p + Q.M < D.n i*(Q.u+1) + k*Q.M := hp
  have hpos : Q.p < D.n i+Q.M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    rw [mul_add, mul_comm k (D.n i)]
    have := Nat.mul_le_mul_left (D.n i) (by omega : Q.u+1 ≤ k)
    omega
  have hr := Q.occupied
  have he := Q.deficit
  have hslot : D.n (D.f i)+(∑ j ∈ D.F i, D.n j) ≤ C := by omega
  have hm : D.margin C i + Q.p = D.n i + Q.M := by
    unfold Net.margin
    omega
  have hall : D.n i*D.rem B i+1+Q.M ≤ k*D.margin C i := by
    nlinarith only [Nat.succ_le_of_lt hpay,congrArg (k*·) hm,congrArg (D.n i*·) h₂]
  have hv := cut (by omega : 0 < D.n i) h₂ hview hall
  have hleft : D.width B i + (D.n i - D.rem B i) ≤ B := by
    have := hn i (D.f i)
    unfold k at hk h₂
    omega
  refine ⟨hslot,hleft,by omega,hv.1,hv.2,?_⟩
  rw [Net.bill, reserve D i hc ho ht hd hs hr]
  dsimp only [Net.baseCost]
  have hu : k*(C-D.n (D.f i)) ≤ B*C :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hl : C-D.n (D.f i) = (∑ j ∈ D.F i, D.n j)+D.margin C i := by
    unfold Net.margin
    omega
  have hx := congrArg (k*·) hl
  rw [mul_add] at hx
  unfold k at hall hu hx
  omega

end Window

end RankCompetition.TR05.Jet.Terminal
