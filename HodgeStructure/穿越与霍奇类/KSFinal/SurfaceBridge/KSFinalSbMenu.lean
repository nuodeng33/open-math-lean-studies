import KSFinalSbThreshold

namespace KSFinal
noncomputable section
namespace SurfaceBridge
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {A : Type} [AddCommMonoid A] {C : A→ℕ→Prop} {N : ℕ} {X : Fin (N+1)→A}

open Finset SpectralMenu

def measured (C : A→ℕ→Prop) (X : Fin (N+1)→A) (ε : ℝ) (p : Quotes C) :=
  univ.filter (OK C X ε p)

def threshold (N j : ℕ) (ε : ℝ) := ∃ s : ℕ, N≤j*s ∧ (s:ℝ)*(1-ε)≤1

variable {ε : ℝ} {j s : ℕ}

theorem Data.required_count (d : Data C X) (h : Covers (OK C X ε) j) :
    threshold (N+1) j ε := by
  obtain ⟨T,hT,hc,hi⟩ := h
  let F := measured C X ε
  obtain ⟨p,_,hp⟩ := exists_max_image T (fun x => (F x).card) hT
  refine ⟨(F p).card,?_,d.capacity (p:=p) fun i hi => (mem_filter.mp hi).2⟩
  have hs : univ ⊆ T.biUnion F := by
    intro i _
    obtain ⟨x,hx,hj⟩ := hi i
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  calc
    N+1 = (univ : Finset (Fin (N+1))).card := by simp
    _ ≤ (T.biUnion F).card := card_le_card hs
    _ ≤ ∑ x∈T,(F x).card := card_biUnion_le
    _ ≤ ∑ _x∈T,(F p).card := sum_le_sum (fun x hx => hp x hx)
    _ = T.card*(F p).card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

def bucket (N s t : ℕ) := (univ : Finset (Fin (N+1))).filter fun i => i.val/s=t

theorem bucket_le (N t : ℕ) (hs : 0<s) : (bucket N s t).card ≤ s := by
  have h : (bucket N s t).image Fin.val ⊆ Ico (t*s) ((t+1)*s) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have he := (mem_filter.mp hi).2
    change i.val/s=t at he
    rw [← he,mem_Ico]
    exact ⟨Nat.div_mul_le_self _ _,by rw [Nat.mul_comm];exact Nat.lt_mul_div_succ _ hs⟩
  have hc := card_le_card h
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico,Nat.succ_mul] at hc
  omega

theorem Data.cover (d : Data C X) (hj : 0<j) :
    Covers (OK C X ε) j ↔ threshold (N+1) j ε := by
  refine ⟨d.required_count,?_⟩
  rintro ⟨s,hc,hs⟩
  have hs' : 0<s := Nat.pos_of_ne_zero fun h => by subst s;simp at hc
  have ht (t : ℕ) : ((bucket N s t).card:ℝ)*(1-ε)≤1 := by
    by_cases he : 0≤1-ε
    · apply le_trans _ hs
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bucket_le N t hs') he
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge he)).trans zero_le_one
  choose p hp using fun t => d.fit (ht t)
  refine ⟨(range j).image p,(nonempty_range_iff.mpr hj.ne').image _,
    card_image_le.trans (card_range _).le,?_⟩
  intro i
  have hi := (Nat.div_lt_iff_lt_mul hs').mpr (i.isLt.trans_le hc)
  exact ⟨p (i.val/s),mem_image_of_mem _ (mem_range.mpr hi),hp _ i
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩

end SurfaceBridge
end
end KSFinal
