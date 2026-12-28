module

public import LogRank.HeavyReadouts

/-! From a possibly very sparse set of local certificates to an
exact monochromatic square. All successful rows may have different
lists of certified positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {f : X → Y → Bool} {Q : X → Y → Prop}
    {c : ℝ} {m n d k g : ℕ}

theorem density_price {N v A : ℕ} (hk : 0 < k) (hm : 0 < m) (ha : A*g < N)
    (hg : 2*k*m ≤ g) (ht : g*N ≤ k*v) :
    m*N + A*m*g < v := by
  have h1 := Nat.mul_lt_mul_of_pos_left ha hm
  have h2 := (Nat.mul_le_mul_right N hg).trans ht
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
  exact lt_of_lt_of_le (by
    have hh := Nat.mul_lt_mul_of_pos_left h1 hk
    linarith only [hh]) h2

theorem sparse_square (ht : 0 ≤ t) (hd : 0 < d)
    (hr : ∀ x, 8*(n*t)*(z x ⬝ᵥ z x) ≤ d) (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, Q x i → localMask z t x (fun y => signedBit (f y i)) c)
    (hk : 0 < k) (hm : 0 < m)
    (he : Fintype.card Y * Fintype.card X ≤ k * total f Q)
    (h₀ : 2*k*m ≤ g) (hg : g ≤ Fintype.card Y)
    (hx : budget (Fintype.card Z) d g * g < Fintype.card X) :
    Grid.HasSquare f m := by
  obtain ⟨w,hw⟩ := dense_columns hg he
  obtain ⟨b,L,R,hr'⟩ := mask_density
    (f := fun x j => f x (w j)) (Q := fun x j => Q x (w j)) ht hd hr hn
    (fun j x => hc (w j) x) (density_price hk hm hx h₀ hw)
  exact ⟨b,L,R.trans w,hr'⟩

open scoped Classical in
def population (Q : X → Y → Prop) :=
  ∑ y, (univ.filter fun x => Q x y).card

def flip (f : X → Y → Bool) := fun x y => !(f x y)

theorem total_join (f : X → Y → Bool) (Q : X → Y → Prop) :
    total f Q + total (flip f) Q = population Q := by
  classical
  unfold total population
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hh := card_filter_add_card_filter_not (s := univ.filter fun x => Q x i)
    (fun x => f x i = true)
  simpa only [filter_filter,markedCount,flip,Bool.not_eq_true,Bool.not_eq_eq_eq_not,
    Bool.not_true,and_comm] using hh

omit [Fintype X] [Fintype Y] in
theorem flip_mask {x : X} {i : Y} (h : localMask z t x (fun y => signedBit (f y i)) c) :
    localMask z t x (fun y => signedBit (flip f y i)) c := by
  rcases h with h|⟨hc,d,v,hv,hx,hs⟩
  · exact Or.inl h
  refine Or.inr ⟨hc,d,v,hv,hx,fun j hj => hs _ ?_⟩
  intro he
  exact hj (congrArg (fun b => signedBit (!b)) ((signed_inj _ _).mp he))

theorem sparse_any (ht : 0 ≤ t) (hd : 0 < d)
    (hr : ∀ x, 8*(n*t)*(z x ⬝ᵥ z x) ≤ d) (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, Q x i → localMask z t x (fun y => signedBit (f y i)) c)
    (hk : 0 < k) (hm : 0 < m)
    (he : Fintype.card X * Fintype.card Y ≤ k * population Q)
    (h₀ : 4*k*m ≤ g) (hg : g ≤ Fintype.card Y)
    (hx : budget (Fintype.card Z) d g * g < Fintype.card X) :
    Grid.HasSquare f m := by
  have hk' : 0 < 2*k := by positivity
  have h' : 2*(2*k)*m ≤ g := by linarith only [h₀]
  rw [← total_join f Q] at he
  rcases le_total (total (flip f) Q) (total f Q) with h|h
  · exact sparse_square ht hd hr hn hc hk' hm (by
      linarith only [he,Nat.mul_le_mul_left k h]) h' hg hx
  obtain ⟨b,L,R,hb⟩ := sparse_square ht hd hr hn
    (fun i x hx => flip_mask (hc i x hx)) hk' hm (by
       linarith only [he,Nat.mul_le_mul_left k h]) h' hg hx
  refine ⟨!b,L,R,fun i j => ?_⟩
  exact (Bool.not_not _).symm.trans (congrArg Bool.not (hb i j))

end LogRank.Angle
