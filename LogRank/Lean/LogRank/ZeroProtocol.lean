module

public import LogRank.ZeroUniform
public import LogRank.GreedyProtocol

/-! Exact agreement with an arbitrary real fit preserves its full
rank bound on a large rectangle before choosing a single direction. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Sparse

open Finset
variable {X Y : Type} {S : Finset X} {T : Finset Y}
    {f : X → Y → Bool} {r g b u R a : ℕ}

theorem exact_block (L : Matrix ↥S ↥T ℝ)
    (hu : 0 < u) (hb : 4*b ≤ u) (hm : (bitMatrix (block f S T)).rank ≤ u)
    (hl : L.rank ≤ u)
    (he : u*nnz (bitMatrix (block f S T)-L) ≤ b*(S.card*T.card)) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ 2^(4*b)*U.card ∧ T.card ≤ 2^(4*b)*V.card ∧
      (bitMatrix (block f U V)).rank ≤ L.rank := by
  by_cases hs : S.Nonempty
  case neg =>
    refine ⟨S,le_rfl,T,le_rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),?_⟩
    apply (Matrix.rank_le_card_height _).trans
    simp [not_nonempty_iff_eq_empty.mp hs]
  by_cases ht : T.Nonempty
  case neg =>
    refine ⟨S,le_rfl,T,le_rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),?_⟩
    apply (Matrix.rank_le_card_width _).trans
    simp [not_nonempty_iff_eq_empty.mp ht]
  let _ := hs.to_subtype
  let _ := ht.to_subtype
  obtain ⟨U,V,hU,hV,hh⟩ := ZeroBlock.agreement _ L hu hb hm hl
    (by rw [Fintype.card_coe,Fintype.card_coe]; exact he)
  refine ⟨ambient U,ambient_subset U,ambient V,ambient_subset V,?_,?_,?_⟩
  · simpa only [Fintype.card_coe,stable_ambient_card] using hU
  · simpa only [Fintype.card_coe,stable_ambient_card] using hV
  apply le_trans (ambient_rank (bitMatrix f) U V)
  have eq : (bitMatrix (block f S T)).submatrix (Subtype.val : ↥U → ↥S)
      (Subtype.val : ↥V → ↥T) = L.submatrix (Subtype.val : ↥U → ↥S)
      (Subtype.val : ↥V → ↥T) := by
    ext i j
    exact hh _ i.property _ j.property
  change ((bitMatrix (block f S T)).submatrix _ _).rank ≤ _
  rw [eq]
  exact L.rank_submatrix_le _ _

variable [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem Edits.zero_extract (h : Edits f r a b g) (hg : 2 ≤ g) (hb : 8*b ≤ r)
    (hf : (bitMatrix f).rank ≤ r) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card ≤ 2^(a+4*b)*U.card ∧ T.card ≤ 2^(a+4*b)*V.card ∧
      (bitMatrix (block f U V)).rank ≤ retain g r := by
  let u := (bitMatrix (block f S T)).rank
  by_cases hh : r/2 < u
  · have hu : u ≤ r := (rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans hf
    obtain ⟨A,hA,B,hB,hx,hy,L,hL,hs⟩ := h S T hh
    have hM : (bitMatrix (block f A B)).rank ≤ u :=
      rank_pullInputs (block f S T) (fun x : ↥A => ⟨x.val,hA x.property⟩)
        (fun y : ↥B => ⟨y.val,hB y.property⟩)
    have hL' : L.rank ≤ u := Nat.le_of_mul_le_mul_left
      ((Nat.le_add_right _ _).trans hL) (by omega)
    obtain ⟨U,hU,V,hV,hu',hv',he⟩ := exact_block L (Nat.zero_lt_of_lt hh)
      (by omega : 4*b ≤ u) hM hL' hs
    refine ⟨U,hU.trans hA,V,hV.trans hB,?_,?_,
      he.trans (((le_retain (by omega : 0 < g)).mpr hL).trans (retain_mono hu))⟩
    · rw [pow_add,mul_assoc]; exact hx.trans (Nat.mul_le_mul_left _ hu')
    rw [pow_add,mul_assoc]; exact hy.trans (Nat.mul_le_mul_left _ hv')
  refine ⟨S,le_rfl,T,le_rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),?_⟩
  apply (le_retain (by omega : 0 < g)).mpr
  have hm := Nat.mul_le_mul_left g (show u*2 ≤ r by omega)
  have hn := Nat.mul_le_mul_right r hg
  rw [← mul_assoc,mul_comm _ 2] at hm
  change g*u+r ≤ g*r
  omega

theorem Edits.zero_direction (h : Edits f r a b g) (hg : 2 ≤ g) (hb : 8*b ≤ r)
    (hf : (bitMatrix f).rank ≤ r) :
    Direction f (retain (2*g) r) (2^(a+4*b)) := by
  have hq := (le_retain (r := r) (by omega : 0 < g)).mp le_rfl
  exact (direction_of_rank_blocks (h.zero_extract hg hb hf)).mono
    ((Nat.div_le_div_right (Nat.add_le_add_right hf _)).trans
      (greedy_retain (by omega : 0 < g) le_rfl hq)) le_rfl

theorem Edits.zero_menu (h : Edits f r a b g) (hg : 2 ≤ g) (hb : 8*b ≤ r)
    (hf : (bitMatrix f).rank ≤ r) :
    realMenuMin f (retain (2*g) r) (2^(a+4*b)*((bitMatrix f).rank+1)) = 0 :=
  (realMenuMin_zero_iff f _ (by positivity)).mpr
    ((h.zero_direction hg hb hf).stripLibrary (Nat.two_pow_pos _))

theorem Rule.zero_protocol (h : Rule R a b g) (hg : 2 ≤ g) :
    AllBelow R (2*g*height R*(a+4*b+height R)+(8*b+3)) := by
  apply fractional_protocol (by omega)
  intro r hr hc X Y _ _ F hf
  exact (h.hereditary hr (by omega) F hf).zero_direction hg (by omega) hf

end LogRank.Sparse
