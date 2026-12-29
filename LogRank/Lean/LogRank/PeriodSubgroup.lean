module

public import LogRank.PeriodDirections

/-! The cost on all cosets lifts to the cost of the whole table by one column message. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}
variable {H : AddSubgroup G} {x : G}
variable {U : Finset G}

omit [Fintype G] in
theorem within (hf : ∀ t ∈ H, Good f c t) (x : G) :
    Fast (onCoset f H x) c := by
  intro a
  have ht := Computes.pullInputs (hf a.val a.property) (id : X → X) (shift H x)
  have he : (fun u v => Translates.change (a.val+·) f u (shift H x v)) =
      Translates.change (a+·) (onCoset f H x) := by
    funext u v
    simp only [Translates.change,onCoset,shift,AddSubgroup.coe_add,add_left_comm a.val]
  rw [← he]
  exact ht

theorem compute_cosets [Fintype X] (hG : Spread.Binary G)
    (hi : Fintype.card G ≤ 2^d * (points H).card) (hr : (bitMatrix f).rank ≤ r)
    (hc : ∀ x, Computes (onCoset f H x) c) :
    Computes f (d+height r+c) := by
  let q := representative (Function.swap f)
  have hsmall := few ((column_card f).trans (Nat.pow_le_pow_right (by decide) hr))
  let g (y : Set.range (Function.swap f)) (x : X) := f x (q y)
  have hs (T : Finset (Set.range (Function.swap f)))
      (ht : ∃ a : G, ∀ y ∈ T, a+q y ∈ points H) : Computes (strip g T) c := by
    obtain ⟨a,ha⟩ := ht
    let p (y : T) : H := ⟨a+q y,mem_points.mp (ha _ y.property)⟩
    have he : (fun y x => onCoset f H a x (p y)) = strip g T := by
      funext y x
      simp only [onCoset,shift,p,Spread.cancel2 hG,strip,g]
    rw [← he]
    exact (hc a).swap.pullInputs p id
  have hg := (shift_extract q hi).compute (Nat.two_pow_pos _) hsmall (select_cost r d) g hs
  have he : (fun x y => g (Set.rangeFactorization (Function.swap f) y) x) = f := by
    funext x y
    exact congrFun (representative_apply (Function.swap f) (Set.rangeFactorization
      (Function.swap f) y)) x
  rw [← he]
  exact hg.swap.pullInputs id (Set.rangeFactorization (Function.swap f))

def denseCost (l b c : ℕ) := 2*b+l+charge l (sumCost b c)

theorem from_dense [Nonempty I] [Fintype X] (hG : Spread.Binary G) (hχ : Signs χ)
    (hd : Fintype.card G ≤ 2^b * S.card) (hs : ∀ x ∈ S, Good f c x)
    (hr : (bitMatrix f).rank ≤ r) :
    Computes f (denseCost (height r) b c) := by
  obtain ⟨H,hi,hf⟩ := generated hG hχ hd hs
  apply compute_cosets hG hi hr
  intro x
  exact Fast.compute (binary_in hG H) (hχ.restrict H) (within hf x)
    ((rank_pullInputs f id (shift H x)).trans hr)

end LogRank.Periods
