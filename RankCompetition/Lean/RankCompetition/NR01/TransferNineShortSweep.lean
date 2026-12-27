module

public import RankCompetition.NR01.TransferNineShortRegistry

/-! The same tree of omissions also sweeps lists with at
least twelve triples. The numeric test receives the
sublength increased by two to keep the same base case. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b : Vector}

lemma visit_short {test : ℕ → ℕ → Bool} {s u : List ℕ} (hs : s.Sublist u) (hc : 12 ≤ s.length)
    (hv : visit test (u.map crown) (u.length-12) (columns u) = true) :
    test (s.length+2) (columns s) = true := by
  have hu := hs.length_le
  have ht := visit_sound (hs.map crown) (by rw [List.length_map,List.length_map];omega) hv
  rw [List.length_map,List.length_map,blend_map,blend_map,Nat.xor_self,Nat.zero_xor,
    show 14+(s.length+(u.length-12)-u.length) = s.length+2 by omega] at ht
  exact ht

def Done (a : ℕ) :=
  ∃ t, visit (shortCheck t) ((possibilities a).map crown) ((possibilities a).length-12)
    (columns (possibilities a)) = true

lemma short_sweep (F : Layer W b)
    (hn : Fintype.card (Points W b) = 26 ∨ Fintype.card (Points W b) = 28)
    (h : ∀ a ∈ candidates, 12 ≤ (possibilities a).length → Done a) : Catalogued W b := by
  obtain ⟨e,a,L,ha,hr,hl,_,he,hc,hf,hv⟩ := short_ranked F (by omega)
  obtain ⟨t,ht⟩ := h a ha (hc.trans hl.length_le)
  exact short_check F e t hr (by rw [he];exact hf) hn (by rw [he,hv];exact visit_short hl hc ht)

lemma short_fork {s : List ℕ} {x t k : ℕ} {u : ℕ → ℕ → Bool}
    (h : visit u s (k+1) x = true) (g : visit u s k (x ^^^ t) = true) :
    visit u (t::s) (k+1) x = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨h,g⟩

end RankCompetition.NR01.Odd.Nine
