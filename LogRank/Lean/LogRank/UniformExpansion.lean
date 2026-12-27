module

public import LogRank.ExceptionalCount
public import LogRank.EncodedGrowth
public import LogRank.ThickRestriction

/-!
Unless there is already a sufficiently large strip of smaller rank,
one common restriction has strict expansion for every encoded subspace
of the specified ambient space. The restriction itself need not
satisfy the stable-table hypothesis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exceptional

open ProductGrowth Relations Sparse Matrix Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {H K n d a D : ℕ} {A : Finset X} {E : Space X}

def Locked (f : X → Y → Bool) (K n : ℕ) : Prop :=
  ∀ U : Finset X, Fintype.card X ≤ U.card * 2^n →
    ¬ Thin f (retain (2*K) (bitMatrix f).rank) U

theorem locked_of_stable (hs : Stable f d a) (hr : 2 ≤ (bitMatrix f).rank)
    (hK : 0 < K) (ha : 2*K*(n+1) ≤ a) : Locked f K n := by
  intro U hu ht
  have h2 := Nat.mul_pos (by decide : 0 < 2) hK
  have hb : Fintype.card X * Fintype.card Y ≤
      2^n * (U.card*(univ : Finset Y).card) := by
    rw [card_univ,← Nat.mul_assoc,Nat.mul_comm (2^n)]
    exact Nat.mul_le_mul_right _ hu
  have hpos : 0 < retain (2*K) (bitMatrix f).rank :=
    (show 0 < (bitMatrix f).rank / 2 by omega).trans_le (half_le_retain hK)
  exact (stable_rank_barrier hs _ _ hpos h2 ((le_retain h2).mp le_rfl) ha hb).not_ge
    ((rank_pullInputs (strip f U) id (Subtype.val : ↥(univ : Finset Y) → Y)).trans ht)

omit [Fintype Y] in
theorem Locked.strip_rank (hl : Locked f K (64*K^3+n))
    (hK : 0 < K) (hE : Thick E A D) (hd : D ≤ 2^n) :
    K*(bitMatrix f).rank ≤ K*(bitMatrix (strip f A)).rank + (bitMatrix f).rank := by
  have hb := hE.1.trans (Nat.mul_le_mul_left _ (hd.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ (64*K^3)))))
  have hh := hl A hb
  rw [Thin,le_retain (by omega : 0 < 2*K),Nat.mul_assoc,Nat.mul_assoc] at hh
  omega

theorem Locked.expands (hl : Locked f K (64*K^3+n))
    (hK : height (bitMatrix f).rank ≤ K) (hE : Thick E A D) (hd : D ≤ 2^n)
    {S : Space ↥A} (hp : 0 < dim S) (he : S ≤ pull (Subtype.val : ↥A → X) E)
    (hs : Encoded S K) :
    K*(bitMatrix f).rank * dim S <
      K*dim (pull (Subtype.val : ↥A → X) (columns f) * S) + 2*(bitMatrix f).rank*dim S := by
  have hk := (height_pos _).trans_le hK
  have hr : (bitMatrix (strip f A)).rank ≤ (bitMatrix f).rank :=
    rank_pullInputs f (Subtype.val : ↥A → X) id
  rw [pull_columns]
  apply expand_transfer hr (hl.strip_rank hk hE hd)
  by_contra! h
  have hdef : Deficit (strip f A) S K := h
  obtain ⟨w,hw,hn,hm⟩ := hdef.library hp hk ((height_mono hr).trans hK) le_rfl hs
  have hb := (hE.2 w (he hw) hn).trans (Nat.mul_le_mul_left _ hd)
  have hw' : (supp w).Nonempty := by
    by_contra h0
    exact hn (funext fun i => by_contra fun hi => h0 ⟨i,(mem_supp w i).mpr hi⟩)
  obtain ⟨U,hu,hU⟩ := hm.big hw'
  have hx : Fintype.card X ≤ (ambient U).card * 2^(64*K^3+n) := by
    rw [stable_ambient_card,pow_add,← Nat.mul_assoc,Nat.mul_comm U.card]
    exact hb.trans (Nat.mul_le_mul_right _ hU)
  apply hl _ hx
  let l (x : ↥(ambient U)) : ↥U :=
    ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
  have he' (x : ↥(ambient U)) : (l x).val.val = x.val := (mem_ambient.mp x.property).choose_spec.2
  have hj := rank_pullInputs (strip (strip f A) U) l id
  simp only [strip,he',id_eq] at hj
  exact hj.trans (hu.trans (retain_mono hr))

end LogRank.Exceptional
