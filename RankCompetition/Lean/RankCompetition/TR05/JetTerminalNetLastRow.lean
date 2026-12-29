module

public import RankCompetition.TR05.JetTerminalNetLastArithmetic

/-!
When all other rows are primary, the scalar strict inequality implies both
the available width and the full cost bound, including the final extra column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Last

variable {B C r s p : ℕ} {I : Type} [Fintype I]

variable (D : Net I) (i : I)

theorem split_sum (hd : D.f i ≠ i) (ho : i ∉ D.F i) (hf : D.f i ∉ D.F i)
    (hk : D.keep i = univ) (v : I → ℕ) :
    (∑ x, v x) = v i + v (D.f i) + ∑ x ∈ D.F i, v x := by
  have hm : i ∉ insert (D.f i) (D.F i) := by simp [ho,Ne.symm hd]
  rw [← hk, Net.keep, sum_insert hm, sum_insert hf, add_assoc]

theorem sum_cost (hd : D.f i ≠ i) (ho : i ∉ D.F i) (hf : D.f i ∉ D.F i)
    (hk : D.keep i = univ) (hc : ∑ i, D.n i = r) (hb : ∀ j, D.n j < B)
    (ht : Fintype.card I*B+2 = r+Fintype.card I+B+s) :
    D.cost B i+B = D.n i+D.n (D.f i)+s := by
  have h (x : I) : B-D.n x-1 + D.n x + 1 = B := by have := hb x; omega
  have he : (∑ x, (B-D.n x-1 + D.n x + 1)) = Fintype.card I*B := by
    simp only [h, sum_const, card_univ, smul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, mul_one, hc] at he
  have hs := split_sum D i hd ho hf hk (fun j => B-D.n j-1)
  have := hb i
  have := hb (D.f i)
  unfold Net.cost
  omega

structure Row (B C : ℕ) : Prop where
  slots : D.n (D.f i)+(∑ j ∈ D.F i, D.n j) ≤ C
  left : D.width B i + (D.n i-D.rem B i) ≤ B
  active : 0 < D.rem B i
  extra : D.rem B i < D.width B i
  capacity : D.n i * D.rem B i + 1 ≤ D.width B i * D.margin C i
  total : D.bill B C i ≤ B*C

theorem row (hd : D.f i ≠ i) (ho : i ∉ D.F i) (hf : D.f i ∉ D.F i)
    (hk : D.keep i = univ) (hc : ∑ i, D.n i = r) (hb : ∀ j, D.n j < B)
    (ht : Fintype.card I*B+2 = r+Fintype.card I+B+s) (hr : r = C+p) (hs : 0 < s)
    (hw : s+2 ≤ B-D.n (D.f i)) (hn : 2*(B-D.n (D.f i)) ≤ D.n i+2)
    (hn' : D.n i ≤ D.n (D.f i)+1)
    (hp : (B-D.n (D.f i))*p < D.n i*(s+1)) : Row D i B C := by
  have hsum := split_sum D i hd ho hf hk D.n
  rw [hc] at hsum
  have hcost := sum_cost D i hd ho hf hk hc hb ht
  have hrm : D.rem B i + (s+1) = B-D.n (D.f i) := by
    unfold Net.rem
    omega
  have he : D.width B i = B-D.n (D.f i) := min_eq_left (by omega)
  have hpn : p < D.n i := by
    by_contra! h
    have hh := Nat.mul_le_mul (show s+1 ≤ B-D.n (D.f i) by omega) h
    rw [mul_comm (s+1)] at hh
    omega
  have hslot : D.n (D.f i)+(∑ j ∈ D.F i, D.n j) ≤ C := by omega
  have hm : D.margin C i = D.n i-p := by unfold Net.margin; omega
  have hcap : D.n i * D.rem B i + 1 ≤ D.width B i * D.margin C i := by
    rw [he, hm, Nat.mul_sub]
    have hpay : D.n i * D.rem B i + D.n i*(s+1) = (B-D.n (D.f i))*D.n i := by
      rw [← mul_add, hrm, mul_comm]
    omega
  refine ⟨hslot, by omega, by omega, by omega, hcap, ?_⟩
  rw [Net.bill, hk, compl_univ, sum_empty, add_zero]
  unfold Net.baseCost
  dsimp only
  have hub : (B-D.n (D.f i))*(C-D.n (D.f i)) ≤ B*C :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hlen : C-D.n (D.f i) = (∑ j ∈ D.F i, D.n j)+D.margin C i := by
    unfold Net.margin
    omega
  have hall := congrArg (fun t => (B-D.n (D.f i))*t) hlen
  rw [mul_add] at hall
  rw [he] at hcap
  omega

end Last

end RankCompetition.TR05.Jet.Terminal
