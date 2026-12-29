module

public import LogRank.PeriodIntersect

/-! Low-cost public shifts of density at least two to the minus b generate a cheap subgroup of index at most four to the b. -/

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

def Good (f : X → G → Bool) (c : ℕ) (t : G) :=
  Computes (Translates.change (t+·) f) c

omit [Fintype G] in
theorem Good.add {y : G} (hx : Good f c x) (hy : Good f d y) :
    Good f (c+d) (x+y) := by
  have he := difference hx (Computes.pullInputs hy id (x+·))
  have ht :
      (fun i j => Translates.change (x+·) f i j ^^ Translates.change (y+·) f i (x+j)) =
      Translates.change (x+y+·) f := by
    funext i j
    simp only [Translates.change,← add_assoc,add_comm y x]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) by decide) _ _ _
  unfold Good
  rw [← ht]
  exact he

omit [Fintype G] in
theorem reachable (hG : Spread.Binary G) (hs : ∀ x ∈ S, Good f c x)
    (hu : ∀ x ∈ U, Good f d x) (hr : spreadMass U n S x ≠ 0) :
    Good f (c+n*d) x := by
  induction n generalizing x with
  | zero =>
    rw [zero_mul,add_zero]
    by_cases h : x ∈ S
    · exact hs _ h
    simp [spreadMass,walk,h] at hr
  | succ n ih =>
    have he : ∑ a ∈ U, spreadMass U n S (x+a) ≠ 0 := by
      intro hz
      apply hr
      rw [show spreadMass U (n+1) S x = avg U (fun a => spreadMass U n S (x+a))
        from smooth_entry _ _ _ _ _,avg,hz,zero_div]
    obtain ⟨a,ha,hn⟩ := exists_ne_zero_of_sum_ne_zero he
    have hh := (ih hn).add (hu _ ha)
    rw [add_assoc x,hG a,add_zero,add_assoc c,← Nat.succ_mul] at hh
    exact hh

def sumCost (b c : ℕ) := (c+(b+1)*(c+c))+(c+(b+1)*(c+c))

theorem generated [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hd : Fintype.card G ≤ 2^b * S.card) (hs : ∀ x ∈ S, Good f c x) :
    ∃ H : AddSubgroup G, Fintype.card G ≤ 2^(2*b) * (points H).card ∧
      ∀ x ∈ H, Good f (sumCost b c) x := by
  obtain ⟨H,U,hq,hu,_,hbal,hfast⟩ := balance hG hχ hd (P := Good f (c+c))
    (fun x hx y hy => (hs _ hx).add (hs _ hy))
  refine ⟨H,hq,?_⟩
  intro x hx
  obtain ⟨y,hy,hz⟩ := overlap hG hχ hu hbal hd hx
  have hh := (reachable hG hs hfast hy).add (reachable hG hs hfast hz)
  rw [Spread.cancel2 hG] at hh
  exact hh

end LogRank.Periods
