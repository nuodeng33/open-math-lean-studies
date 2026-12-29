module

public import LogRank.SpectrumDensity

/-! The same pair of hard input sets obstructs both positive scores, and hence approximate protocols of low depth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

open LogRank.Positive SignTest

variable [Fintype X] [Fintype Y] {S A' : Finset X} {T D : Finset Y}

def price (k b : ℕ) := k+1+height b+4*(b+1)

theorem bound_scores (hc : Core f s c S T) (hs : A' ⊆ S) (ht : D ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*D.card)
    (h : q+price k b ≤ c) {P : Bool → ↥A' → ↥D → ℝ}
    (hp : ∀ w, Cost (P w) ((2:ℝ)^k)) :
    scores (block f A' D) s b P < (A'.card:ℝ)*D.card := by
  have hu := hc.left.inherit hs hx h
  have hv := hc.right.inherit ht hy h
  have hn := hu.nonempty
  have hm := hv.nonempty
  by_contra! he
  have hh : ∃ U ⊆ A', ∃ V ⊆ D, ∃ w,
        A'.card*D.card ≤ 2^(k+1+height b)*(U.card*V.card) ∧
        s*misses f U V w ≤ (b+1)*(U.card*V.card) := by
    rw [← Fintype.card_coe A',← Fintype.card_coe D] at he
    obtain ⟨I,J,w,hp',hi⟩ := validate hp he
    rw [Fintype.card_coe,Fintype.card_coe] at hp'
    exact ⟨ambient I,Sparse.ambient_subset _,ambient J,Sparse.ambient_subset _,w,
      by simpa using hp',by rwa [miss_ambient,stable_ambient_card,stable_ambient_card]⟩
  obtain ⟨U,hU,V,hV,w,ha,he'⟩ := hh
  have hr := hc.high
  have hy' := SignTest.side (card_pos.mpr hn)
    (show D.card*A'.card ≤ 2^(k+1+height b)*(V.card*U.card) by
      rwa [Nat.mul_comm D.card,Nat.mul_comm V.card]) (card_le_card hU)
  have hx' := SignTest.side (card_pos.mpr hm) ha (card_le_card hV)
  have ht' : (s+(target U V w).rank)/2 ≤ (s+1)/2 := Nat.div_le_div_right (Nat.add_le_add_left (rank_target U V w) s)
  unfold price at h
  rcases Greedy.strip_of_edits U V (target U V w) (by omega : 0 < s) hc.rank
    (show 4*(b+1) ≤ s by omega) he' with hleft|hright
  · obtain ⟨A,hA,hi,hthin⟩ := hleft
    apply hu
    refine ⟨A,hA.trans hU,?_,hthin.mono ht'⟩
    unfold price
    rw [pow_add 2 (k+1+height b) (4*(b+1)),mul_assoc]
    exact hx'.trans (Nat.mul_le_mul_left _ (hi.trans
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : 4*(b+1) ≠ 0) 2))))
  obtain ⟨B,hB,hi,hthin⟩ := hright
  apply hv
  refine ⟨B,hB.trans hV,?_,hthin.mono ht'⟩
  unfold price
  rw [pow_add 2 (k+1+height b) (4*(b+1)),mul_assoc]
  exact hy'.trans (Nat.mul_le_mul_left _ hi)

end LogRank.Spectrum
