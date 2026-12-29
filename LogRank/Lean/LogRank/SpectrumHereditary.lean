module

public import LogRank.SpectrumPerturb

/-! Exclude local exact protocols and obtain a nuclear inequality on the same rectangle that carries the unerased cubes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {S A' : Finset X} {T D : Finset Y}

theorem no_piece (hc : Core f s c S T) (hs : A' ⊆ S) (ht : D ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*D.card)
    (h : q+k ≤ c) : ¬ Piece (block f A' D) k := by
  intro hp
  obtain ⟨U,V,hu,hv,w,he⟩ := hp.mono_block
  have hl : (bitMatrix (block f (ambient U) (ambient V))).rank ≤ 1 := by
    apply le_trans (Sparse.ambient_rank (bitMatrix f) U V)
    have hk := bit_block_rank (f := block f A' D) (b := w)
      (Subtype.val : ↥U → ↥A') (Subtype.val : ↥V → ↥D) (fun i j => he i i.property j j.property)
    exact hk.trans (by cases w <;> decide)
  have hu' := hc.left.inherit hs hx h
  have hv' := hc.right.inherit ht hy h
  have h₁ : ((bitMatrix f).rank+1)/2 ≤ (s+1)/2 := Nat.div_le_div_right (Nat.add_le_add_right hc.rank 1)
  rcases thin_of_rank_block (f := f) (ambient U) (ambient V) hl with hr|hr
  · exact hu' ⟨_,Sparse.ambient_subset _,by simpa using hu,hr.mono h₁⟩
  exact hv' ⟨_,Sparse.ambient_subset _,by simpa using hv,hr.mono h₁⟩

theorem cheap_piece [Nonempty X] [Nonempty Y]
    (h₀ : 1 ≤ 2*L) (hr : (commMatrix f).rank ≤ s)
    (h : nuclear (Paths.signed f) ≤ areaRoot X Y*L) :
    Piece f (⌊charge s L⌋₊+2) := by
  obtain ⟨p,k,v,b,hw,hr',he,hb⟩ := Blend.parameters h₀ s
  obtain ⟨U,V,hu,hv,hp⟩ := clip (Paths.signed f) (by linarith) h
  have ht := hw.support.big
  have hj : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hq : b^8500 ≤ ⌊charge s L⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow,Volume.charge]
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [hb]
  refine ⟨U,V,1,b^8500,by simpa using hu,by simpa using hv,by omega,?_⟩
  apply hw.protocol _ (zero_le_one.trans h₀) he hp
  exact (Nat.add_le_add_right ((rank_pullInputs f (Subtype.val : U → X)
    (Subtype.val : V → Y)).trans hr) 1).trans hr'

theorem lower_trace (hc : Core f s c S T) (hs : A' ⊆ S) (ht : D ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*D.card)
    (h₀ : 1 ≤ 2*L) (h : q+(⌊charge s L⌋₊+2) ≤ c) :
    areaRoot ↥A' ↥D*L < nuclear (Paths.signed (block f A' D)) := by
  let _ := ((hc.left.inherit hs hx h).nonempty).to_subtype
  let _ := ((hc.right.inherit ht hy h).nonempty).to_subtype
  apply lt_of_not_ge
  intro hm
  apply no_piece hc hs ht hx hy h
  exact cheap_piece h₀ ((rank_pullInputs f (Subtype.val : A' → X)
    (Subtype.val : D → Y)).trans hc.rank) hm

end LogRank.Spectrum
