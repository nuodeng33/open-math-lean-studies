module

public import LogRank.GreedyClean
public import LogRank.StripLibrary

/-!
A uniform improvement of the sparse-edit criterion. The exponent for
the size lost during each extraction no longer contains the reciprocal
of the fractional rank saving.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sparse

variable {r u g q a b n : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem greedy_retain (hg : 0 < g) (hu : u ≤ r) (hq : g*q+u ≤ g*u) :
    (r+q)/2 ≤ retain (2*g) r := by
  have hq' : q ≤ retain g r := (le_retain hg).mpr hq |>.trans (retain_mono hu)
  have ht := (le_retain hg).mp hq'
  apply (le_retain (Nat.mul_pos (by decide : 0 < 2) hg)).mpr
  have hh := Nat.mul_le_mul_left g (Nat.mul_div_le (r+q) 2)
  rw [← Nat.mul_assoc,Nat.mul_comm g 2,Nat.mul_add] at hh
  rw [Nat.mul_assoc 2 g r]
  omega

theorem Edits.greedy (h : Edits f r a b g) (hg : 2 ≤ g) (hb : 8*b ≤ r)
    (hf : (bitMatrix f).rank ≤ r) :
    Direction f (retain (2*g) r) (2^(a+(8*b+1))) := by
  apply extracts_or_of_pairs
  intro S T
  let u := (bitMatrix (block f S T)).rank
  have hu : u ≤ r := (rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans hf
  by_cases h0 : r/2 < u
  · obtain ⟨A,hA,B,hB,hx,hy,L,hL,hs⟩ := h S T h0
    have he : r * nnz (bitMatrix (block f A B) - L) ≤ 2*b*(A.card*B.card) := by
      apply le_trans (Nat.mul_le_mul_right _ (show r ≤ 2*u by omega))
      rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
      exact Nat.mul_le_mul_left 2 hs
    have hk := greedy_retain (by omega : 0 < g) hu hL
    have hv : 4*(2*b) ≤ r := by omega
    rcases Greedy.strip_of_edits (f := f) A B L (by omega) hf hv he with h'|h'
    · obtain ⟨U,hU,hc,hr⟩ := h'
      refine Or.inl ⟨U,hU.trans hA,?_,hr.mono hk⟩
      rw [pow_add 2 a,Nat.mul_assoc]
      exact hx.trans (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _
        (show 2 ≤ 2^(8*b+1) from Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 8*b+1)))))
    obtain ⟨V,hV,hc,hr⟩ := h'
    refine Or.inr ⟨V,hV.trans hB,?_,hr.mono hk⟩
    rw [pow_add 2 a,Nat.mul_assoc]
    exact hy.trans (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))))
  have hgu : g*u+r ≤ g*r := by
    have hh := Nat.mul_le_mul_left g (show u*2 ≤ r by omega)
    have hh' := Nat.mul_le_mul_right r hg
    rw [← mul_assoc,mul_comm _ 2] at hh
    omega
  have hh := (Nat.div_le_div_right (Nat.add_le_add_right hf u) (c := 2)).trans
    (greedy_retain (by omega : 0 < g) (le_refl r) hgu)
  rcases thin_of_rank_block (f := f) S T (le_refl u) with h'|h'
  · exact Or.inl ⟨S,le_rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),h'.mono hh⟩
  exact Or.inr ⟨T,le_rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),h'.mono hh⟩

theorem Edits.greedy_library (h : Edits f r a b g) (hg : 2 ≤ g) (hb : 8*b ≤ r)
    (hf : (bitMatrix f).rank ≤ r) :
    StripLibrary f (retain (2*g) r) (2^(a+(8*b+1))*((bitMatrix f).rank+1)) :=
  (h.greedy hg hb hf).stripLibrary (Nat.two_pow_pos _)

end LogRank.Sparse
