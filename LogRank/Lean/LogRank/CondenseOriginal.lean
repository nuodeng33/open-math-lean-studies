module

public import LogRank.CondenseTypical

/-! Replace each sampled list by distinct positions among the original inputs. Local pullbacks recover all repetitions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool}

theorem pad [Fintype X] (l : Fin m → X) (hx : m ≤ Fintype.card X) :
    ∃ (u : Fin m ↪ X) (a : Fin m → Fin m), ∀ i, u (a i) = l i := by
  have hh : (univ.image l).card ≤ m := card_image_le.trans (by simp)
  obtain ⟨A,ha,_,he⟩ := exists_subsuperset_card_eq (subset_univ _) hh (by simpa using hx)
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥A = m by simpa using he)
  let v (i : Fin m) : ↥A := ⟨l i,ha (mem_image_of_mem _ (mem_univ _))⟩
  refine ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _),e ∘ v,fun i => ?_⟩
  change (e.symm (e (v i))).val = l i
  rw [e.symm_apply_apply]

def Square (f : X → Y → Bool) (m c : ℕ) :=
  ∃ (l : Fin m ↪ X) (e : Fin m ↪ Y), c < detCommComplexity (fun i j => f (l i) (e j))

variable [Fintype X] [Fintype Y]

theorem Robust.square (h : Robust f m c) (hx : m ≤ Fintype.card X)
    (hy : m ≤ Fintype.card Y) : Square f m c := by
  obtain ⟨l,e,he⟩ := h.choose
  obtain ⟨a,b,hb⟩ := pad l hx
  obtain ⟨u,v,hv⟩ := pad e hy
  have ht := ((computes_min (fun i j => f (a i) (u j))).pullInputs b v).cost_le
  simp only [hb,hv] at ht
  exact ⟨a,u,he.trans_le ht⟩

theorem dimensions (h : n+1 < detCommComplexity f) :
    2^n ≤ Fintype.card X ∧ 2^n ≤ Fintype.card Y := by
  constructor
  · exact (lt_of_not_ge (fun hn => h.not_ge (computes_row_count f
      ((Fintype.card_range_le f).trans hn)).cost_le)).le
  exact (lt_of_not_ge (fun hn => h.not_ge (computes_column_count f
    ((Fintype.card_range_le (Function.swap f)).trans hn)).cost_le)).le

end LogRank.Condense
