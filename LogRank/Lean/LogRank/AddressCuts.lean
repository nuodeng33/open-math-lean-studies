module

public import LogRank.AddressTrigger

/-! Choose at most (r+1)^2 actual cuts without changing which
pairs are separated. The rank r belongs to the full table of
independent dictionaries on the given set of address words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Address

open Finset Orbit
variable {X I Q : Type} [Fintype I] [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {f : Finset I → Bool} {g : X → X → Bool}
    {m n d r t : ℕ}

def crossed (a : X → I → Q) (f : Finset I → Bool) (z : X × X) (c : Cut a f) :=
  flipBits (full f a) z.1 (select c false) && flipBits (full f a) z.2 (select c true)

theorem crossed_iff (x y : X) (c : Cut a f) :
    crossed a f (x,y) c = true ↔ InSide c x false ∧ InSide c y true := by
  simp only [crossed,Bool.and_eq_true,side_test]

variable [Fintype X] [Fintype Q]

instance cutFinite : Fintype (Cut a f) := Fintype.ofInjective
  (fun c : Cut a f => (c.H,c.p)) (by
    rintro ⟨H,p,h,hp⟩ ⟨H',p',h',hp'⟩ he
    have he' : (H,p)=(H',p') := he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
    rfl)

theorem crossed_rank (a : X → I → Q) (f : Finset I → Bool) :
    (bitMatrix (crossed a f)).rank ≤ ((bitMatrix (full f a)).rank+1)^2 := by
  let u := flipBits (full f a)
  apply (rank_pullInputs (Dilute.table u u) id
    (fun c : Cut a f => (select c false,select c true))).trans
  rw [Dilute.rank_table,sq]
  exact Nat.mul_le_mul (flip_rank_le _) (flip_rank_le _)

def Detects (g : X → X → Bool) (c : Fin m → Cut a f) : Prop :=
  ∀ x y, g x y = false → ∃ i, InSide (c i) x false ∧ InSide (c i) y true

theorem Rule.compress (h : Rule g f a) :
    ∃ m ≤ ((bitMatrix (full f a)).rank+1)^2, ∃ c : Fin m → Cut a f, Detects g c := by
  obtain ⟨c,hc⟩ := row_separator (crossed a f)
  refine ⟨_,crossed_rank a f,c,fun x y hy => ?_⟩
  have he (u : Cut a f) : crossed a f (x,x) u = false := by
    apply Bool.eq_false_iff.mpr
    intro hx
    exact (crossed_iff _ _ _ |>.mp hx).elim (disjoint_sides h.1 u x)
  by_contra! hk
  have ht : crossed a f (x,y) = crossed a f (x,x) := by
    apply (hc _ _).mpr
    intro i
    rw [he,Bool.eq_false_iff]
    intro hz
    obtain ⟨hu,hv⟩ := (crossed_iff _ _ _).mp hz
    exact hk i hu hv
  obtain ⟨u,hu⟩ := cut_exists h hy
  have hv := (crossed_iff _ _ _).mpr hu
  rw [ht,he] at hv
  contradiction

end LogRank.Address
