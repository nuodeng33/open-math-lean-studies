module

public import StructureCompetition.Physical45.SecantBound

/-! One bank of eight registers supplies both last inputs and the old high readouts. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}
variable {τ : D → ℝ} {w : D → Eleven} {t : ℝ[X]}
variable {d : D → Thirteen} {z : D → Marks45.Chart} {v : D → ℝ}

structure LastRead (b : D → ℝ) (S : D → Bank 8) (t : ℝ[X]) (τ : D → ℝ)
    (z : D → Marks45.Chart) : Prop extends Early b S where
  hi : Wire b S (fun x => F t (C (τ x)*X) (z x))
  lo : Wire b S (fun x => G t (C (τ x)*X) (z x))
  extra : Wire b S (fun x => freePart t (C (τ x)*X) (z x).1)

theorem six_gates [CompactSpace D] (y : Center) (hb : Continuous b) (hτ : Continuous τ)
    (hz : Continuous z) (hs : ∀ x, Strict (z x)) :
    ∃ R : D → Bank 8, Stage R ∧ LastRead b R y.t τ z := by
  have hw : Continuous (fun x => (z x).1) := hz.fst
  obtain ⟨A,ha,h⟩ := four_gates y hb hτ hw (fun x => (hs x).fourth)
  have hp (x : D) : root (z x) (minus (z x)) :=
    (position_roots (hs x).distinct.le).mpr (Or.inr rfl)
  have hq (x : D) : root (z x) (plus (z x)) :=
    (position_roots (hs x).distinct.le).mpr (Or.inl rfl)
  have hm := minus_continuous.comp hz
  have hn := plus_continuous.comp hz
  obtain ⟨p,h₅,hp'⟩ := append_arm ha h hτ hz hm (fun x => (hs x).split _ (hp x))
  obtain ⟨q,h₆,hq'⟩ := append_arm h₅ (h.old p) hτ hz hn (fun x => (hs x).split _ (hq x))
  obtain ⟨hf,hg⟩ := interpolate_arms hm hn hz (fun x => (position_order (hs x).distinct).ne)
    hp hq (hp'.old q) hq'
  exact ⟨_,h₆,((h.toEarly.old p).old q),hf,hg,((h.freeWire hw).old p).old q⟩

theorem seven_gates [CompactSpace D] (y : Center) (hb : Continuous b) (hτ : Continuous τ)
    (hz : Continuous z) (hs : ∀ x, Strict (z x)) {l : D → ℝ} (hl : Continuous l)
    {e : D → ℝ[X]} (he : ∀ R : D → Bank 8, Early b R → Wire b R e) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, Seven B
      (restore y.t (C (τ x)*X) (z x) (e x) (l x) (b x))
      (taylor (b x) (F y.t (C (τ x)*X) (z x)))
      (taylor (b x) (G y.t (C (τ x)*X) (z x))) := by
  obtain ⟨R,hr,h⟩ := six_gates y hb hτ hz hs
  exact hr.finish h.hi h.lo (((fresh R b _).add (h.extra.old _)).add
    ((he R h.toEarly).old _) |>.scale hl)

end
end StructureCompetition.Physical45.Weights
