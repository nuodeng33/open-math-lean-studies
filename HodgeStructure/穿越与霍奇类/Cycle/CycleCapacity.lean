import CycleGains

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

variable {e : ℕ}

/-- A live reading following the earliest success blocks a whole run
of endpoints. At most e+1 successes remain in any r consecutive slots. -/
theorem capacity (F : Modes r) (hr : 2 ≤ r) (x : Profile r) (b : ℕ) :
    ((range r).filter (fun k => Ends F x e (b+k))).card ≤ e+1 := by
  let S := (range r).filter (fun k => Ends F x e (b+k))
  change S.card ≤ e+1
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    obtain ⟨ha,hend⟩ := mem_filter.mp (show a ∈ S from S.min'_mem hs)
    obtain ⟨z,hz,hv⟩ := live F hr x (b+a+(e+1))
    have ht : r ≤ e+1+z := by
      by_contra! ht
      exact hv (by rw [Nat.add_assoc];exact hend _ (by omega) ht)
    let k := e+1+z-r
    have hke : k ≤ e := by unfold k;omega
    have hline : read F x (b+a+r+k) ≠ 0 := by
      rw [show b+a+r+k=b+a+(e+1)+z by unfold k;omega]
      exact hv
    have hsub : S ⊆ Ico a (a+k+1) ∪ Ico (r+k-e) r := by
      intro i hi
      have ham : a ≤ i := S.min'_le _ hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      have hi' := mem_range.mp h₁
      rw [mem_union,mem_Ico,mem_Ico]
      by_contra! hf
      have ht' := h₂ (a+r+k-i) (by omega) (by omega)
      exact hline (by rwa [show b+a+r+k=b+i+(a+r+k-i) by omega])
    have hup := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico,Nat.card_Ico] at hup
    omega
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
  omega

variable {A : Type} (F : A → Modes r)

theorem short_lower (hr : 2 ≤ r) (hm : r ≤ m)
    (h : Covers (slack F m e b N) j) : min N r ≤ j*(e+1) := by
  obtain ⟨T,_,hc,h⟩ := h
  let W (x : A × Profile r) := (range r).filter (fun k => Ends (F x.1) x.2 e (b+k))
  have hsub : range (min N r) ⊆ T.biUnion W := by
    intro k hk
    have hh := mem_range.mp hk
    let i : Fin N := ⟨k, by omega⟩
    obtain ⟨x,hx,heq⟩ := h i
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_range.mpr (by omega),
      (slack_iff (b := b) (e := e) F hr hm x i).mp heq⟩⟩
  calc
    min N r = (range (min N r)).card := (card_range _).symm
    _ ≤ (T.biUnion W).card := card_le_card hsub
    _ ≤ ∑ x ∈ T, (W x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ T, (e+1) := sum_le_sum (fun x _ => capacity (F x.1) (e := e) hr x.2 b)
    _ = T.card*(e+1) := by simp
    _ ≤ j*(e+1) := Nat.mul_le_mul_right _ hc

end Renewal
end SpectralMenu
end
