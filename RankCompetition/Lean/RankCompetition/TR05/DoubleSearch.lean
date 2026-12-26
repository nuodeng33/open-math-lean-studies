module

public import RankCompetition.TR05.DoubleBase

/-!
An extended recursive test permits a checked mixed certificate at
any stage. It also allows a height-one pair or the general rank bound
as a leaf, with all decompositions lifted back to the original chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Doubles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Confluence
variable {d h k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {p : Full n}

open RankCompetition.TR05.Confluence.Band RankCompetition.TR05.Confluence.Band.Search

abbrev Library := List (List ℕ × ℕ)
def Works (l : Library) := ∀ v ∈ l, Ready v.1 v.2

def visit (A : Library) : ℕ → List ℕ → ℕ → Bool
  | 0,_,_ => false
  | t+1,l,k =>
    scan 1 l k || (A.any fun v => (l == v.1) && decide (k ≤ v.2)) ||
    (decide (4 ≤ l.length) && l.dedup.any fun c =>
      let r := l.erase c
      let q := (k+c-1)/c
      decide (k ≤ c*q) && decide (0 < len r) &&
        decide (k*2+q*(2*len r-1) ≤ r.prod) && visit A t r q)

def WorksAt (n : Fin d → ℕ) (S : Finset (Fin d)) (k : ℕ) :=
  ∀ p : Full n, Band.Fits (chart p S) k

theorem visit_sound {t : ℕ} {A : Library} (ha : Works A)
    (hn : ∀ i, 2 ≤ n i) {l : List ℕ} (h : FitsList n S l) (hs : visit A t l k = true) :
    WorksAt n S k := by
  induction t generalizing k S l with
  | zero => contradiction
  | succ t ih =>
    rw [visit,Bool.or_eq_true,Bool.or_eq_true] at hs
    rcases hs with (hs|hs)|hs
    · exact fun p => (scan_sound h hs).sound p hn
    · simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
      obtain ⟨v,hv,rfl,hk⟩ := hs
      exact fun p => (ha _ hv h p).down hk
    simp only [List.any_eq_true,Bool.and_eq_true,List.mem_dedup,decide_eq_true_eq] at hs
    obtain ⟨_,c,hc,⟨⟨hq,hp⟩,hm⟩,hr⟩ := hs
    obtain ⟨i,hi,rfl,he⟩ := h.remove hc
    have hf := ih he hr
    rw [← he.total] at hp hm
    rw [← he.volume] at hm
    intro p
    have ha' := hn i
    have hpos : 0 < Fintype.card (Coord p (S.erase i)) := by rw [card_coord];exact hp
    have hg := Band.balanced (Insert.frame p (S.erase i) i (notMem_erase _ _)) (by omega)
      hq (hf p) hpos (by rw [card_coord,card_cell];exact hm)
    rwa [insert_erase hi] at hg

end RankCompetition.TR05.Radix.Doubles
