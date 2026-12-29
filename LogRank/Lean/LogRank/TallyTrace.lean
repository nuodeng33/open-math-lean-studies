module

public import LogRank.CondenseLinear
public import LogRank.SampleFreeze
public import LogRank.SubtableFibers

/-! A charge for adaptive choices on lists of paired inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


abbrev Words (Z : Type) (m : ℕ) := Finset (Fin m → Z)

def Frozen (W : Words Z m) (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, ∀ x ∈ W, ∀ y ∈ W, x i = y i

variable {W V U : Words Z m} {S T Q : Finset (Fin m)} {a e : ℕ}

theorem Frozen.sub (hs : Frozen W S) (hv : V ⊆ W) : Frozen V S :=
  fun i hi x hx y hy => hs i hi x (hv hx) y (hv hy)

variable [Fintype Z]

def mass (W : Words Z m) (S : Finset (Fin m)) :=
  W.card * Fintype.card Z ^ S.card

/-- A loss of b bits and at most a new positions exposed. The mass
accounts for the values of all exposed positions exactly once. -/
structure Trace (W V : Words Z m) (S T : Finset (Fin m)) (b a : ℕ) : Prop where
  sub : V ⊆ W
  alive : V.Nonempty
  inc : S ⊆ T
  size : T.card ≤ S.card + a
  fixed : Frozen V T
  charge : mass W S ≤ 2^b * mass V T

theorem Trace.trans (u : Trace W V S T b a) (v : Trace V U T Q c e) :
    Trace W U S Q (b+c) (a+e) := by
  refine ⟨v.sub.trans u.sub, v.alive, u.inc.trans v.inc, ?_, v.fixed, ?_⟩
  · have := u.size
    have := v.size
    omega
  · rw [pow_add,mul_assoc]
    exact u.charge.trans (Nat.mul_le_mul_left _ v.charge)

theorem Trace.weaken (u : Trace W V S T b a) (hb : b ≤ c) (ha : a ≤ e) :
    Trace W V S T c e :=
  ⟨u.sub, u.alive, u.inc, u.size.trans (Nat.add_le_add_left ha _), u.fixed,
    u.charge.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))⟩

theorem stay (hw : W.Nonempty) (hs : Frozen W S) : Trace W W S S b a :=
  ⟨Subset.rfl,hw,Subset.rfl,Nat.le_add_right _ _,hs,
    Nat.le_mul_of_pos_left _ (by positivity)⟩

omit [Fintype Z] in
theorem survive (hw : W.Nonempty) (hc : W.card ≤ b * V.card) : V.Nonempty := by
  by_contra hv
  rw [not_nonempty_iff_eq_empty.mp hv,card_empty,mul_zero] at hc
  exact (card_pos.mpr hw).not_ge hc

theorem bucket [Fintype A] (hw : W.Nonempty) (hs : Frozen W S)
    (hc : Fintype.card A ≤ 2^b) (P : A → (Fin m → Z) → Prop)
    (hp : ∀ w ∈ W, ∃ α, P α w) :
    ∃ α, ∃ V, Trace W V S S b 0 ∧ ∀ w ∈ V, P α w := by
  obtain ⟨α,V,hv,hl,ha⟩ := Sample.fix_code W hw P hp
  refine ⟨α,V,⟨hv,survive hw hl,Subset.rfl,by omega,hs.sub hv,?_⟩,ha⟩
  unfold mass
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_right _ hc))

theorem expose [Nonempty Z] (hw : W.Nonempty) (hs : Frozen W S)
    (Q : Finset (Fin m)) :
    ∃ V, Trace W V S (S ∪ Q) 0 Q.card := by
  obtain ⟨V,hv,hc,hf⟩ := Subtable.restrict_pos (Q \ S) W
  refine ⟨V,hv,survive hw hc,subset_union_left,card_union_le _ _,?_,?_⟩
  · intro i hi
    by_cases h : i ∈ S
    · exact (hs.sub hv) i h
    exact hf i (mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_left h,h⟩)
  · unfold mass
    have he : (S ∪ Q).card = (Q \ S).card + S.card := by
      rw [← card_union_of_disjoint sdiff_disjoint,union_comm (Q \ S) S,union_sdiff_self_eq_union]
    rw [pow_zero,one_mul,he,pow_add,← mul_assoc,mul_comm V.card]
    exact Nat.mul_le_mul_right _ hc

end LogRank.Tally
