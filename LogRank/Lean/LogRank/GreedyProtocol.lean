module

public import LogRank.GreedyRigidity

/-! Iterating a fractional rank saving in the deterministic binary
protocol model. Uniformity is only required up to a fixed rank cap. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Sparse

variable {R r a b g h d n c : ℕ}

/-- No rounding up of the reduced rank is needed. -/
theorem fractional_aux
    (hg : 2 ≤ g)
    (step : ∀ r ≤ R, c < r → StripStep r (retain g r) (2^h))
    (n : ℕ) (hr : r ≤ R) (stop : r*(g-1)^n < g^n) :
    AllBelow r (n*(h+height R) + (c+1)) := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero,pow_zero,mul_one] at stop
    intro X Y _ _ f hf
    exact (computes_rank_succ f).weaken (by omega)
  | succ n ih =>
    by_cases hc : r ≤ c
    · intro X Y _ _ f hf
      exact (computes_rank_succ f).weaken (by omega)
    have hg' : 0 < g := by omega
    have hs : g*retain g r + r ≤ g*r := (le_retain hg').mp le_rfl
    have ht : retain g r ≤ r := Nat.le_of_mul_le_mul_left (by omega) hg'
    have hnext : retain g r * (g-1)^n < g^n := by
      apply Nat.lt_of_mul_lt_mul_left (a := g)
      rw [← mul_assoc,← pow_succ']
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _
        (show g*retain g r ≤ (g-1)*r by rw [Nat.sub_mul,one_mul]; omega))
      rwa [mul_comm (g-1),mul_assoc,← pow_succ']
    rw [Nat.succ_mul,add_assoc,add_left_comm]
    apply (step r hr (by omega)).compute (Nat.two_pow_pos _)
    · rw [pow_add]
      exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ hr).trans (lt_two_height R))
    exact ih (ht.trans hr) hnext

theorem fractional_protocol
    (hg : 2 ≤ g)
    (step : ∀ r ≤ R, c < r → StripStep r (retain g r) (2^h)) :
    AllBelow R (g*height R*(h+height R)+(c+1)) := by
  apply fractional_aux hg step _ le_rfl
  have he : 2*(g-1)^g ≤ g^g :=
    double_le_pow (by omega) (by omega) (by
      rw [Nat.mul_sub,mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))])
  rw [pow_mul,pow_mul]
  calc
    _ < 2^height R * ((g-1)^g)^height R :=
      Nat.mul_lt_mul_of_pos_right (lt_two_height _) (pow_pos (pow_pos (by omega) g) _)
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left he _

variable {X Y : Type} {S : Finset X} {T : Finset Y}

theorem ambient_reindex (U : Finset ↥S) :
    ∃ e : ↥(ambient U) ≃ ↥U, ∀ i, (e i).val.val = i.val := by
  let e (x : ↥(ambient U)) : ↥U :=
    ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
  have he (x : ↥(ambient U)) : (e x).val.val = x.val :=
    (mem_ambient.mp x.property).choose_spec.2
  let i (x : ↥U) : ↥(ambient U) := ⟨x.val.val,ambient_mem x.property⟩
  exact ⟨⟨e,i,fun x => Subtype.ext (he x),fun x => Subtype.ext (Subtype.ext (he (i x)))⟩,he⟩

theorem transport_edits (f : X → Y → Bool) (U : Finset ↥S) (V : Finset ↥T)
    (L : Matrix ↥U ↥V ℝ) (hl : g*L.rank+r ≤ g*r)
    (he : r * nnz (bitMatrix (block (block f S T) U V) - L) ≤ b*(U.card*V.card)) :
    ∃ L' : Matrix ↥(ambient U) ↥(ambient V) ℝ, g*L'.rank+r ≤ g*r ∧
      r * nnz (bitMatrix (block f (ambient U) (ambient V)) - L') ≤
        b*((ambient U).card*(ambient V).card) := by
  obtain ⟨e,hx⟩ := ambient_reindex U
  obtain ⟨d,hy⟩ := ambient_reindex V
  refine ⟨L.submatrix e d,(Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Matrix.rank_submatrix_le _ _ _)) _).trans hl,?_⟩
  rw [stable_ambient_card,stable_ambient_card]
  refine le_trans (Nat.mul_le_mul_left r (Nat.le_of_eq ?_)) he
  unfold nnz
  refine Finset.card_equiv (Equiv.prodCongr e d) ?_
  rintro ⟨i,j⟩
  rw [Finset.mem_filter,Finset.mem_filter]
  simp [bitMatrix,block,hx,hy]
  rfl

/-- The hypotheses automatically pass to all large-rank submatrices. -/
theorem Rule.hereditary (h : Rule R a b g) (hr : r ≤ R) (hc : 2 < r)
    [Fintype X] [Fintype Y] (f : X → Y → Bool) (hf : (bitMatrix f).rank ≤ r) :
    Edits f r a b g := by
  intro S T u hu
  have hr' : (bitMatrix (block f S T)).rank ≤ R :=
    (rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans (hf.trans hr)
  obtain ⟨U,V,hU,hV,L,hL,he⟩ := h _ _ (block f S T) (show 2 ≤ u by omega) hr'
  rw [Fintype.card_coe] at hU hV
  refine ⟨ambient U,ambient_subset U,ambient V,ambient_subset V,?_,?_,?_⟩
  · simpa only [stable_ambient_card] using hU
  · simpa only [stable_ambient_card] using hV
  exact transport_edits f U V L hL he

theorem Rule.strip_step (h : Rule R a b g) (hg : 2 ≤ g) (hr : r ≤ R) (hc : 8*b+2 < r) :
    StripStep r (retain (2*g) r) (2^(a+(8*b+1))) := by
  intro X Y _ _ f hf
  exact (h.hereditary hr (by omega) f hf).greedy hg (by omega) hf

/-- Explicit bit cost with the linear dependence on g and the
logarithmic cost of transmitting a strip index. -/
theorem Rule.greedy_protocol (h : Rule R a b g) (hg : 2 ≤ g) :
    AllBelow R (2*g*height R*(a+(8*b+1)+height R)+(8*b+3)) :=
  fractional_protocol (by omega) (fun _ hr hc => h.strip_step hg hr hc)

end LogRank.Sparse
