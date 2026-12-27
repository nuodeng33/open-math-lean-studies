module

public import RankCompetition.NR01.GaleSweepPivot
public import RankCompetition.NR01.GaleSweepRoute

/-!
The packed deck is an acceleration of the support and sign data. Its comparison with the mathematical board checks all five slots at every index.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

open Bits

variable {E : Board} {L i j k l t r : ℕ} {X : ℕ → ℕ}
variable {d : Raw.Deck} {s : Raw.State} {p : Raw.Plan}

def entry (d : Raw.Deck) (i k : ℕ) := Raw.arc (Raw.line d i) k

structure Fits (E : Board) (d : Raw.Deck) : Prop where
  size : d.size = E.size
  tile : ∀ i < E.size, Raw.tile d i = E.tile i
  col : ∀ i < E.size, get 196 d.cols i = E.last (E.tile i)
  arc : ∀ i < E.size, ∀ k < 5,
    Raw.dst (entry d i k) = E.move i k ∧
    Raw.pos (entry d i k) = E.first (united E i (E.move i k)) ∧
    Raw.neg (entry d i k) = E.last (united E i (E.move i k))

def compare (E : Board) (d : Raw.Deck) : Bool :=
  d.size == E.size && (List.range E.size).all fun a =>
    Raw.tile d a == E.tile a && get 196 d.cols a == E.last (E.tile a) &&
    (List.range 5).all fun z =>
      let f := entry d a z
      let u := united E a (E.move a z)
      Raw.dst f == E.move a z && Raw.pos f == E.first u && Raw.neg f == E.last u

theorem verified (h : compare E d) : Fits E d := by
  simp only [compare,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  refine ⟨h.1, fun a ha => (h.2 a ha).1.1, fun a ha => (h.2 a ha).1.2,?_⟩
  intro i hi k hk
  obtain ⟨⟨hu,hh⟩,ht⟩ := (h.2 i hi).2 k hk
  exact ⟨hu,hh,ht⟩

def allRejected (p : Raw.Plan) := p.ends.all fun a => Flag.witness a.word a.length a.hint

theorem none_listed (h : Route E L X) (hp : allRejected p) {q : ℕ} (hq : Written E L X q)
    {a : Raw.Exception} (ha : a ∈ p.ends) (he : a.length = L) (hw : a.word = q) : False := by
  have hh := List.all_eq_true.mp hp _ ha
  rw [he,hw,h.endTest q hq] at hh
  contradiction

theorem Fits.edge (H : Route E L X) (F : Fits E d) (ht : t < L)
    (hk : k < 5) (h : E.move (X t) k = X (t+1)) :
    Raw.dst (entry d (X t) k) = X (t+1) ∧
    Raw.pos (entry d (X t) k) = lhs E X t ∧
    Raw.neg (entry d (X t) k) = rhs E X t := by
  have he := F.arc _ (H.valid t ht) k hk
  rwa [h] at he

theorem run_five {g : ℕ → Bool} (h : Raw.five g) (hk : k < 5) : g k := by
  simp only [Raw.five,Bool.and_eq_true] at h
  interval_cases k
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  exact h.2

end RankCompetition.NR01.Gale.Sweep
