module

public import RankCompetition.TR05.JetTriangleDigits
public import RankCompetition.TR05.JetDuoProduce

/-!
Use the spare column in the longer spatial axis to fit two overlapping blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
open Duo
variable (D : Sizes a b c q r x y s)
include D

/-- An offset w at each row determines the second jet of length w+1. -/
theorem Sizes.pack (hq : 3 ≤ q) (W : Fin c → ℕ)
    (hw : ∀ i, W i + 2 ≤ q)
    (hb : ∀ i, let f := turn D.pos
               let u := q+bit r (f i)
               let v := q+bit r (f (f i))
               r + ((u-1)^2+1) + (W i)^2 ≤ (a-v)*(b-v)+v+(W (f i))^2 ∧
               (W i+1+u+v ≤ b ∨ W i+u+v ≤ W (f i)+a)) :
    Allocated a b c r := by
  let f := turn D.pos
  let l (i : Fin c) := W i + 1
  let B : Data (Fin c) := ⟨fun i => load q r i - l i,l,f,f⟩
  have h₀ := D.pos
  have hp (i) : 0 < B.p i := by
    change 0 < q+bit r i - (W i+1)
    have := hw i
    omega
  have he (i) : B.size i = load q r i := by
    change q+bit r i - (W i+1) + (W i+1) = q+bit r i
    have := hw i
    omega
  have hg (i) : B.size i = q+bit r i := he i
  have hh (i) : B.size i + B.size (f i) ≤ a := by
    rw [hg,hg]
    have h := D.pair i
    have := D.first
    unfold f
    omega
  have hi : ∑ i, B.size i = r := by simp_rw [he];exact load_sum D.pos D.lo D.hi
  have hl : 2*c < r := (Nat.mul_lt_mul_of_pos_right (show 2 < q by omega) (by omega : 0<c)).trans_le D.lo
  refine ⟨Fin c,inferInstance,B,Fintype.card_fin _,fun i => ⟨hp i,Nat.succ_pos _⟩,hi,
    by rwa [Fintype.card_fin],distinct D.pos,distinct D.pos,period D.pos,hh,fun i => ?_,fun i => ?_⟩
  · have hx := (hb i).2
    have ha := hh (f i)
    have hlt := D.lt
    have hy := hw i
    have hz := hw (f i)
    have hb' := hw (f (f i))
    change W i+1+B.size (f (f i)) ≤ a ∧ W i+1+B.size (f i)+B.size (f (f i)) ≤ b ∨
      B.size (f (f i)) + (q+bit r (f i)-(W (f i)+1)) + (W i+1)+1 ≤ a+if a<b then 1 else 0
    rw [hg,hg,ite_eq_left hlt]
    rw [hg,hg] at ha
    dsimp only [f] at *
    omega
  have hf : B.first (f i) + (W (f i))^2 = (B.size (f i)-1)^2+1 := by
    have hv := first_cost (hp (f i)) (show 0<B.l (f i) from Nat.succ_pos _)
    have hh' : B.l (f i)-1=W (f i) := Nat.add_sub_cancel ..
    rw [hh'] at hv
    exact hv
  have hy : B.last i = (W i)^2 := by change (W i+1-1)^2=_;rw [Nat.add_sub_cancel]
  have hv : B.size (f (f i)) ≤ r := by
    rw [hg]
    have := small (r:=r) (f (f i))
    have ht := (Nat.mul_le_mul_left q h₀).trans D.lo
    omega
  have hx := (hb i).1
  change r-B.size (f (f i)) + B.first (f i) + B.last i ≤
    (a-B.size (f (f i)))*(b-B.size (f (f i)))
  rw [hg,hy]
  rw [hg] at hv hf
  dsimp only [f] at *
  omega

end RankCompetition.TR05.Jet.Triangle
