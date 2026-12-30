import NormPrefix

namespace NormTensor

open Finset
noncomputable section

variable {k n : ℕ} {R : Type*} [CommRing R]

def before (s : Finset (Fin k)) (p : Fin k) := s.filter fun q => q < p

def col (x : Word k n) (p : Fin k) := (before (occ x (x p)) p).card

def Tableau (x : Word k n) := Balanced x ∧ Lattice x

theorem before_mono {s : Finset (Fin k)} {p q : Fin k} (h : p ≤ q) :
    before s p ⊆ before s q := by
  intro t ht
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1, lt_of_lt_of_le (mem_filter.mp ht).2 h⟩

theorem before_strict {s : Finset (Fin k)} {p q : Fin k} (h : p < q) (hp : p ∈ s) :
    (before s p).card < (before s q).card := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (before_mono h.le)).mpr
    ⟨p,mem_filter.mpr ⟨hp,h⟩,by simp [before]⟩

theorem before_lt {s : Finset (Fin k)} {p : Fin k} (hp : p ∈ s) :
    (before s p).card < s.card := by
  exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ s)).mpr
    ⟨p,hp, by simp⟩)

theorem before_inj {s : Finset (Fin k)} {p q : Fin k} (hp : p ∈ s) (hq : q ∈ s)
   (e : (before s p).card = (before s q).card) : p = q := by
  rcases lt_trichotomy p q with h|h|h
  · exact ((before_strict h hp).ne e).elim
  · exact h
  · exact ((before_strict h hq).ne e.symm).elim

theorem before_full {s : Finset (Fin k)} {t : ℕ} (h : t < s.card) :
    ∃ p ∈ s, (before s p).card = t := by
  let f := fun p => (before s p).card
  have hi : Set.InjOn f (s : Set (Fin k)) := fun _ ha _ hb e => before_inj ha hb e
  have he : s.image f = range s.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (before_lt hp)
    · rw [card_image_of_injOn hi, card_range]
  exact mem_image.mp (he.symm ▸ mem_range.mpr h : t ∈ s.image f)

theorem col_injective (x : Word k n) {p q : Fin k}
    (hc : col x p = col x q) (hx : x p = x q) : p = q := by
  unfold col at hc
  rw [hx] at hc
  exact before_inj (mem_occ.mpr hx) (mem_occ.mpr rfl) hc

theorem col_surjective {x : Word k n} (b : Balanced x) (p : Fin k) (i : Fin n) :
    ∃ q, x q = i ∧ col x q = col x p := by
  have ht : col x p < (occ x i).card := by
    rw [b i (x p)]
    exact before_lt (mem_occ.mpr rfl)
  obtain ⟨q,hq,hc⟩ := before_full ht
  exact ⟨q,mem_occ.mp hq, by simpa only [col,mem_occ.mp hq] using hc⟩

theorem col_order {x : Word k n} (h : Lattice x) {p q : Fin k}
    (hc : col x p = col x q) (lt : x q < x p) : q < p := by
  by_contra hn
  have le : p < q := lt_of_le_of_ne (le_of_not_gt hn) (by
    intro e
    exact lt.ne (congrArg x e.symm))
  have bound : initial x p (x q) ⊆ before (occ x (x q)) q := by
    intro z hz
    obtain ⟨hz1,hz2⟩ := mem_initial.mp hz
    exact mem_filter.mpr ⟨mem_occ.mpr hz1,lt_of_le_of_lt hz2 le⟩
  have strict : before (occ x (x p)) p ⊂ initial x p (x p) := by
    have sub : before (occ x (x p)) p ⊆ initial x p (x p) := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_initial.mpr ⟨mem_occ.mp h1,h2.le⟩
    exact (ssubset_iff_of_subset sub).mpr
      ⟨p,mem_initial.mpr ⟨rfl,le_rfl⟩,by simp [before]⟩
  have hl : col x p < col x q :=
    lt_of_lt_of_le (card_lt_card strict) ((h p (x q) lt).trans (card_le_card bound))
  exact hl.ne hc

theorem rect_size {x : Word k n} (b : Balanced x) (i : Fin n) :
    k = n * (occ x i).card := by
  have a : ∑ j, (occ x j).card = k := by
    have xcard (j : Fin n) : (occ x j).card = ∑ p, if x p = j then 1 else 0 := by
      simp [occ, sum_boole]
    simp_rw [xcard]
    rw [sum_comm]
    simp
  apply a.symm.trans
  calc
    _ = ∑ _j : Fin n, (occ x i).card := sum_congr rfl (fun j _ => b j i)
    _ = _ := by simp

def Match (x y : Word k n) (σ : Equiv.Perm (Fin k)) : Prop :=
  ∀ p, col x (σ p) = col x p ∧ x (σ p) = y p

theorem match_unique (x y : Word k n) {σ τ : Equiv.Perm (Fin k)} (h : Match x y σ)
    (g : Match x y τ) : σ = τ := by
  apply Equiv.ext
  intro p
  exact col_injective x ((h p).1.trans (g p).1.symm)
    ((h p).2.trans (g p).2.symm)

theorem match_injective {x y : Word k n} {σ : Equiv.Perm (Fin k)} (h : Match x y σ)
    {p q : Fin k} (hc : col x p = col x q) (hy : y p = y q) : p = q := by
  apply σ.injective
  exact col_injective x ((h p).1.trans (hc.trans (h q).1.symm))
    ((h p).2.trans (hy.trans (h q).2.symm))

theorem match_surjective {x y : Word k n} {σ : Equiv.Perm (Fin k)} (h : Match x y σ)
    (b : Balanced x) (p : Fin k) (i : Fin n) :
    ∃ q, y q = i ∧ col x q = col x p := by
  obtain ⟨q,hq,hc⟩ := col_surjective b p i
  have h1 := h (σ.symm q)
  rw [Equiv.apply_symm_apply] at h1
  exact ⟨_,h1.2.symm.trans hq,h1.1.symm.trans hc⟩

theorem match_order {x y : Word k n} {σ : Equiv.Perm (Fin k)} (h : Match x y σ)
    (a : Lattice x) : toLex x ≤ toLex y := by
  by_contra! contra
  obtain ⟨p,hp,hlt⟩ := contra
  have lt : x (σ p) < x p := (h p).2.trans_lt hlt
  have hl : σ p < p := col_order a (h p).1.symm lt
  have eq := match_injective h (h p).1.symm ((h p).2.symm.trans (hp (σ p) hl).symm)
  exact hl.ne eq.symm

end
end NormTensor
