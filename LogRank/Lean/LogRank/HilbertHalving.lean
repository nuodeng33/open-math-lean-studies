module

public import LogRank.HilbertChoice

/-! A single halving step from the local power criterion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open SignTest
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {j t R c : ℕ}

def chargeAt (j t : ℕ) := 2^j+price j t+4

theorem All.direction (h : All f j) (hr : 4 ≤ R) (hc : R ≤ 4^(j+t)+1)
    (hf : (bitMatrix f).rank ≤ R) :
    Direction f ((R+1)/2) (2^chargeAt j t) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨A,hA⟩ := not_forall.mp hn
  have ha : A.Nonempty := by
    by_contra he
    exact hA (empty_side _ _ _ he)
  intro D
  by_cases hd : D.Nonempty
  · let _ := ha.to_subtype
    let _ := hd.to_subtype
    have hx : (bitMatrix (block f A D)).rank ≤ R :=
      (rank_pullInputs f (Subtype.val : ↥A → X) (Subtype.val : ↥D → Y)).trans hf
    exact (split_sides hr hf A D ha hd
      ((h ↥A ↥D Subtype.val Subtype.val).patch hx hc)).resolve_left hA
  exact empty_side _ _ _ hd

def stepCost (j t : ℕ) := 60000*(t+1)*2^j

theorem charge_le (hc : R ≤ 4^(j+t)+1) :
    chargeAt j t+height R ≤ stepCost j t := by
  have hh : height R ≤ 2*(j+t)+2 := by
    have he : 4^(j+t) = 2^(2*(j+t)) := (pow_mul 2 2 (j+t)).symm
    rw [he] at hc
    exact (height_mono hc).trans (height_level _)
  have hp : j < 2^j := Nat.lt_two_pow_self
  have ht : t ≤ t*2^j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  unfold stepCost chargeAt price SparsePhase.areaCost
  rw [pow_succ]
  nlinarith only [hh,hp,ht,Nat.zero_le j,Nat.zero_le t]

def Cost (j R c : ℕ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    All f j → (bitMatrix f).rank ≤ R → Computes f c

theorem half (hr : 4 ≤ R) (hc : R ≤ 4^(j+t)+1)
    (next : Cost j ((R+1)/2) c) : Cost j R (stepCost j t+c) := by
  intro X Y _ _ f h hf
  obtain ⟨n,m,hn,hm,l,r,_,_,_,ht,_,hw,_⟩ := finite_reduction f
  let g := fun i k => f (l i) (r k)
  have hg : All g j := h.pull _ _
  have hs := hg.direction hr hc (ht.trans_le hf)
  have hb : 2^chargeAt j t * (R+1) ≤ 2^stepCost j t := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (charge_le hc))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (lt_two_height R)
  have hl : 2^(bitMatrix f).rank < 2^(R+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  apply (hw _).mp
  rcases hs with hx|hy
  · exact hx.compute (Nat.two_pow_pos _) (by rw [Fintype.card_fin]; exact hn.trans_lt hl)
      hb g (fun _ hs => next _ _ _ (hg.pull _ _) hs)
  exact (hy.compute (Nat.two_pow_pos _) (by rw [Fintype.card_fin]; exact hm.trans_lt hl)
    hb (Function.swap g) (fun _ hs => next _ _ _ (hg.swap.pull _ _) hs)).swap

end LogRank.Correlation
