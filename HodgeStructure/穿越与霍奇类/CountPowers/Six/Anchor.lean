import DoubleMatching

namespace SixRows

variable {V W I J A : Type*} [AddCommMonoid A]

/-- An abstract replacement relation. Multiplicities are retained.
There is no cancellation or division in the ambient monoid. -/
structure Anchor (V W I J A : Type*) [AddCommMonoid A] where
  allowed : Atom V I × Atom W J → Prop
  base : A
  inverse : A
  offL : A
  offR : A
  source : Atom V I × Atom W J → A
  left : Atom V I → A
  right : Atom W J → A
  has : A → Prop
  empty : has 0
  exchange : ∀ p, allowed p → ∀ a,
    has (left p.1 + right p.2 + inverse + a) → has (source p + a)
  pairLeft : ∀ x a, has (offL + base + a) → has (left x + left (flip x) + a)
  pairRight : ∀ y a, has (offR + base + a) → has (right y + right (flip y) + a)
  diagonal : ∀ a, has a → has (base + inverse + a)
  opposite : ∀ a, has a → has (offL + offR + a)

variable (d : Anchor V W I J A)

theorem twoSteps (x : Atom V I) (y : Atom W J) (a : A) (h : d.has a) :
    d.has (d.left x + d.left (flip x) + d.right y + d.right (flip y) +
      d.inverse + d.inverse + a) := by
  rw [show d.left x + d.left (flip x) + d.right y + d.right (flip y) +
      d.inverse + d.inverse + a =
      d.left x + d.left (flip x) + (d.right y + d.right (flip y) +
        (d.inverse + d.inverse + a)) by ac_rfl]
  apply d.pairLeft
  rw [add_left_comm]
  apply d.pairRight
  have g := d.opposite _ (d.diagonal _ (d.diagonal _ h))
  convert g using 1
  ac_rfl

theorem pairedWords {u : Multiset (Atom V I)} {v : Multiset (Atom W J)} (p : Paired u v) :
    d.has ((u.map d.left).sum + (v.map d.right).sum + u.card • d.inverse) := by
  induction p with
  | empty => simpa using d.empty
  | @both x y u v _ ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,succ_nsmul]
    convert twoSteps d x y _ ih using 1
    ac_rfl

theorem trade (t : Multiset (Atom V I × Atom W J)) (hs : ∀ p ∈ t, d.allowed p) (a : A)
    (h : d.has (((t.map Prod.fst).map d.left).sum + ((t.map Prod.snd).map d.right).sum +
      t.card • d.inverse + a)) :
    d.has ((t.map d.source).sum + a) := by
  induction t using Multiset.induction_on generalizing a with
  | empty => simpa using h
  | cons p u ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,add_assoc]
    apply d.exchange p (hs p (Multiset.mem_cons_self _ _))
    rw [add_left_comm]
    apply ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,succ_nsmul] at h
    convert h using 1
    ac_rfl

theorem fromPairing (t : Multiset (Atom V I × Atom W J)) (hs : ∀ p ∈ t, d.allowed p)
    (p : Paired (t.map Prod.fst) (t.map Prod.snd)) :
    d.has (t.map d.source).sum := by
  have g := pairedWords d p
  rw [Multiset.card_map] at g
  have f := trade d t hs 0 (by rwa [add_zero])
  rwa [add_zero] at f

variable [DecidableEq V] [DecidableEq W] [DecidableEq I] [DecidableEq J]
  {G : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

open Atom

theorem fromTests {χ : I → Binary G} {ψ : J → Binary G}
    (hχ : Distinct χ) (hψ : Distinct ψ)
    (inputs : Multiset (Atom V I × Atom W J)) (hs : ∀ p ∈ inputs, d.allowed p)
    (hl : ∀ v, Even ((inputs.map Prod.fst).count (standard v)))
    (hr : ∀ w, Even ((inputs.map Prod.snd).count (standard w)))
    (hz : ∀ g, (inputs.map (fun p => measure χ g p.1)).sum = 0)
    (ht : ∀ g, (inputs.map (fun p => measure ψ g p.2)).sum = 0) :
    d.has (inputs.map d.source).sum :=
  fromPairing d _ hs (assemble hχ hψ inputs hl hr hz ht)

end SixRows
