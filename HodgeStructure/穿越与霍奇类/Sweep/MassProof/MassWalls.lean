import MassWeight

/-! Finite chambers and the oriented residue balance on a curve. -/
namespace MassWalls
open Finset
open scoped Classical

variable {P W : Type*}

theorem opposite (s : Finset P) (b : P → ℤ) (p : P) (hp : p ∈ s)
    (h0 : ∑ a ∈ s, b a = 0) (he : 0 < b p) :
    ∃ a ∈ s, b a < 0 := by
  by_contra h
  have h₁ : ∀ a ∈ s, 0 ≤ b a :=
    fun a ha => le_of_not_gt fun hh => h ⟨a,ha,hh⟩
  exact (not_lt_of_ge ((single_le_sum h₁ hp).trans_eq h0)) he

/-- Each step is a generic crossing of one wall. The oriented residues of
    adjacent top cones are measured in an ordering beginning with this face.
    A positive cone leaving the direction has every negative cone entering it. -/
structure Fan (t c : P → ℤ) (d : ℤ) (W : Type*) where
  cells : W → Finset P
  full : ∀ p, c p ≠ 0 → ∃ w, p ∈ cells w
  quota : ∀ w, ∑ p ∈ cells w, |c p| ≤ d
  step : W → W → Prop
  join : ∀ w w', Relation.ReflTransGen step w w'
  face : ∀ w w' p, step w w' → p ∈ cells w → t p ≠ 0 → p ∉ cells w' →
    ∃ (s : Finset P) (b : P → ℤ), p ∈ s ∧ 0 < b p ∧ (∑ a ∈ s, b a) = 0 ∧
       (∀ a ∈ s, b a = t a ∨ b a = -t a) ∧ (∀ a ∈ s, b a < 0 → a ∈ cells w')

namespace Fan
variable {t c : P → ℤ} {d : ℤ} (F : Fan t c d W)

theorem advance {w w' : W} (e : F.step w w') (h : ∃ p ∈ F.cells w, t p ≠ 0) :
    ∃ p ∈ F.cells w', t p ≠ 0 := by
  obtain ⟨p,hp,ht⟩ := h
  by_cases h' : p ∈ F.cells w'
  · exact ⟨p,h',ht⟩
  obtain ⟨s,b,hs,hb,h0,hsign,hin⟩ := F.face w w' p e hp ht h'
  obtain ⟨a,ha,hneg⟩ := opposite s b p hs h0 hb
  refine ⟨a,hin a ha hneg,?_⟩
  rcases hsign a ha with h | h <;> omega

theorem anywhere {p : P} (hp : t p ≠ 0) (hc : c p ≠ 0) (w : W) :
    ∃ a ∈ F.cells w, t a ≠ 0 := by
  obtain ⟨w₀,h₀⟩ := F.full p hc
  induction F.join w₀ w with
  | refl => exact ⟨p,h₀,hp⟩
  | tail _ e ih => exact F.advance e ih

theorem exclusive {w : W} {p a : P} (hp : p ∈ F.cells w) (ha : a ∈ F.cells w)
    (hne : p ≠ a) (hc : |c a| = d) : c p = 0 := by
  have hin : p ∈ (F.cells w).erase a := mem_erase.mpr ⟨hne,hp⟩
  have hh := single_le_sum (f:=fun j => |c j|) (fun j _ => abs_nonneg (c j)) hin
  rw [sum_erase_eq_sub ha, hc] at hh
  have hq := F.quota w
  exact abs_nonpos_iff.mp (hh.trans (sub_nonpos.mpr hq))

include F in
theorem complete {p₀ : P} (hp : t p₀ ≠ 0) (hd : 0 < d)
    (hs : ∀ a, t a ≠ 0 → |c a| = d) (p : P) (ht : t p = 0) :
    c p = 0 := by
  by_contra hn
  have hpos : c p₀ ≠ 0 := abs_pos.mp (by rw [hs p₀ hp]; exact hd)
  obtain ⟨w,hw⟩ := F.full p hn
  obtain ⟨a,ha,hne⟩ := F.anywhere hp hpos w
  exact hn (F.exclusive hw ha (fun h => hne (h ▸ ht)) (hs a hne))

end Fan

variable {I : Type*} [Fintype I] {N : ℤ} {d : I → ℤ} {r : I → P → ℤ}

theorem relation (hb : ∀ p i, |r i p| ≤ d i) (hd : ∀ i, 0 < d i)
    (he : ∑ i, d i = N) (hn : ∃ p, ∑ i, r i p ≠ 0) (hm : ∀ p, N ∣ (∑ i, r i p))
    (i : I) (F : Fan (fun p => ∑ j, r j p) (r i) (d i) W) (p : P) :
    d i * (∑ j, r j p) = N * r i p := by
  by_cases hx : ∑ j, r j p = 0
  · obtain ⟨p₀,h₀⟩ := hn
    have hsub := F.complete (p₀:=p₀) h₀ (hd i)
      (fun a h => MassWeight.absHit (hb a) he h (hm a) i) p hx
    rw [hx,hsub,mul_zero,mul_zero]
  · exact MassWeight.hitRelation (hb p) he hx (hm p) i

end MassWalls
