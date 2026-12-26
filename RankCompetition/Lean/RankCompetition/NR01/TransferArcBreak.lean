module

public import RankCompetition.NR01.TransferArcAverage
public import RankCompetition.NR01.TransferArcCuts
public import RankCompetition.NR01.TransferArcEdges

/-! For any positive cell receiving more than one contribution
there is a positive contributor with a cut on the shorter arc
between its endpoints crossed by no tight chord inside that arc. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open Diagonals

variable {n r t : ℕ} {p : Cell n} {u v : Fin n → ℝ}

lemma diagram (ht : t < 2*n) (hn : 3 ≤ n)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : ∀ i j, u i*v j ≤ slack n i j) :
    Diagram (arrows (tight u v) t) := by
  constructor
  · rintro _ _ ⟨p,hp,rfl,rfl⟩
    have := (gap_size hn ht (mem_filter.mp hp).2.1).1
    omega
  · rintro _ _ ⟨p,hp,rfl,rfl⟩
    exact (gap_size hn ht (mem_filter.mp hp).2.1).2.2
  rintro _ _ _ _ ⟨p,hp,rfl,rfl⟩ ⟨q,hq,rfl,rfl⟩
  exact shift_nest ht (bounds p).2 (bounds p).1 (bounds q).2 (bounds q).1
    (noncross hn hu hv hs hp hq) (noncross hn hu hv hs hq hp)

def spanned (T : Finset (Cell n)) (p : Cell n) :=
  Cuts (arrows T (origin p)) (first (origin p) p) (last (origin p) p)

lemma spanned.raise (ho : Odd n) (hn : 3 ≤ n)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : ∀ i j, u i*v j ≤ slack n i j)
    (hp : 0 < slack n p.1 p.2) (hl : u p.1*v p.2 < slack n p.1 p.2)
    (hh : spanned (tight u v) p) :
    ∃ q, strength n (first (origin p) p) (last (origin p) p) < q ∧
      ratio n (u p.1*v p.2) q := by
  obtain ⟨ht,hx,hy⟩ := origin_size p
  obtain ⟨w,m,hw⟩ := arrows_assign ho hn ht (Subset.refl (tight u v))
  obtain ⟨h₁,_,h₂⟩ := gap_size hn ht hp
  have d := diagram ht hn hu hv hs
  have hh' := (Cuts.increasing hh d (by omega)).odd d h₂
  cases hh' with
  | one h =>
    obtain ⟨q,hq,hq₁,hq₂⟩ := h
    obtain rfl := unique_ends ht hq₁ hq₂
    exact (hl.ne (mem_filter.mp hq).2.2).elim
  | step h g t =>
    have h₃ := m.long _ _ h
    have h₄ := m.long _ _ g
    obtain ⟨_,ht,hr⟩ := t.bound m (by omega)
    rw [← hw]
    exact m.extend h g (t.long m) (by omega) ht hr

theorem separated (ho : Odd n) (hn : 3 ≤ n)
    {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k j, 0 ≤ V k j)
    (he : ∀ i j, slack n i j = ∑ k, U i k * V k j)
    (hp : 0 < slack n p.1 p.2) (hl : ∀ k, U p.1 k * V k p.2 < slack n p.1 p.2) :
    ∃ k, 0 < U p.1 k * V k p.2 ∧ ¬spanned (tight (fun i => U i k) (V k)) p := by
  have hs (k i j) : U i k * V k j ≤ slack n i j := by
    rw [he]
    exact single_le_sum (s := univ) (f := fun l => U i l*V l j)
      (fun _ _ => mul_nonneg (hu _ _) (hv _ _)) (mem_univ _)
  have hh := ratio.entry ho hn (site_angle hn (origin_size p).1 hp)
  obtain ⟨k,hk,hne⟩ := ratio.missing (f := fun k => U p.1 k * V k p.2) ho hn
    (fun _ => mul_nonneg (hu _ _) (hv _ _)) hp (he _ _) hh
  exact ⟨k,hk,fun h => hne (h.raise ho hn (fun i => hu i k) (hv k) (hs k) hp (hl k))⟩

end RankCompetition.NR01.Transfer.Arc
