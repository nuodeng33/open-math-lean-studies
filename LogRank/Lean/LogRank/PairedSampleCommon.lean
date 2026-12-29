module

public import LogRank.PairedSampleFees

/-! Apply the counting lemma on an unaugmented pair of lists, with no supplied corner. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

def pure (l : Z → X) (hm : m ≤ 2^n) : Deck Z X m n := ⟨∅,l,by simpa⟩

def sample (f : X → Y → Bool) (l : Z → X) (e : Z → Y) (w : Fin m → Z)
    (i j : Fin m) := f (l (w i)) (e (w j))

theorem repr (l : Z → X) (w : Fin m → Z) (hm : m ≤ 2^n)
    (x : ↥((pure l hm).labels w)) :
    ∃ j, l (w j) = x.val := by
  obtain ⟨u,_,hu⟩ := mem_image.mp x.property
  cases u with
  | inl v => exact False.elim (notMem_empty _ v.property)
  | inr i => exact ⟨i,hu⟩

variable {f : X → Y → Bool} {l : Z → X} {e : Z → Y} {w : Fin m → Z}

theorem patch (hm : m ≤ 2^n) (h : Computes (sample f l e w) n) :
    Relay.Patch f ((pure l hm).labels w) ((pure e hm).labels w) n := by
  choose u hu using repr l w hm
  choose v hv using repr e w hm
  have hh := h.pullInputs u v
  simp only [sample,hu,hv] at hh
  exact of_cut hh

variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z] {W : Words Z m}

theorem common (hr : (commMatrix f).rank ≤ r) (q : Size a r (t+1) m)
    (hW : Fintype.card Z^m ≤ 2^(3*a+5+a*m)*W.card)
    (hu : ∀ w ∈ W, Computes (sample f l e w) (t+1)) :
    ∃ (R : Finset X) (C : Finset Y), Relay.Patch f R C (t+2) ∧
      Fintype.card Z ≤ 2^(14*a+18)*(univ.filter fun z => l z ∈ R ∧ e z ∈ C).card := by
  let D := pure l q.sample
  let E := pure e q.sample
  obtain ⟨I,J,B,U,T,hi,hj,_,hk,v,p,h⟩ := prepare (D := D) (E := E) hr hW
    (fun w j => patch q.sample (hu w j))
  obtain ⟨V,Q,R,C,u,hc,hq⟩ := tree Z m (t+1) t p v.alive v.fixed h
  rw [hj] at u
  obtain ⟨ht,hb⟩ := fees q hi hk le_rfl
  refine ⟨R,C,hc,volume (v.trans u) ht hb _ (fun w j i => mem_filter.mpr
    ⟨mem_univ _,(hq w j).1 (D.pos_mem w i),(hq w j).2 (E.pos_mem w i)⟩)⟩

end LogRank.PairedSample
