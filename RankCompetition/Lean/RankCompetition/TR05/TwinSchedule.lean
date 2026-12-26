module

public import RankCompetition.TR05.BandBounds
public import RankCompetition.TR05.TwinFrame

/-!
Assign each pair to a coefficient plane. Each plane can test
a larger list, up to the same capacity. Unassigned angular
coefficients on such a list will simply be set to zero.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

structure Plan (C D J I L : Type) where
  row : J × Bool ↪ C
  home : D → J
  slot : D → I
  order : J → I ⊕ L ≃ D
  here : ∀ d, order (home d) (.inl (slot d)) = d

variable {k l b c : ℕ}

theorem allot (s : Finset (Fin l)) (hs : s.card ≤ k) (hk : k ≤ l) :
    ∃ e : Fin k ⊕ Fin (l-k) ≃ Fin l, ∀ d ∈ s, ∃ i, e (.inl i) = d := by
  obtain ⟨S,h₁,_,h₂⟩ := exists_subsuperset_card_eq (subset_univ s) hs
    (by simpa using hk)
  let a : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [h₂])).symm
  let f := Equiv.sumCompl (fun d => d ∈ S)
  have hc : Fintype.card {d : Fin l // d ∉ S} = l-k := by
    have hm := Fintype.card_congr f
    simp only [Fintype.card_sum,Fintype.card_fin] at hm
    have ht : Fintype.card {d : Fin l // d ∈ S} = k := by rw [Fintype.card_coe,h₂]
    omega
  let b := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(Equiv.sumCongr a b).trans f,?_⟩
  intro d hd
  let v : ↥S := ⟨d,h₁ hd⟩
  refine ⟨a.symm v,?_⟩
  change (a (a.symm v)).val = d
  rw [a.apply_symm_apply]

theorem plan (h : 0 < b) (hc : 2*b ≤ c) (hk : k ≤ l) (hl : l ≤ b*k) :
    Nonempty (Plan (Fin c) (Fin l) (Fin b) (Fin k) (Fin (l-k))) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin b × Bool) ≤ Fintype.card (Fin c) by simpa [mul_comm] using hc)
  obtain ⟨g,hg⟩ := Confluence.Band.schedule h hl
  choose e he using fun j => allot _ (hg j) hk
  choose h hh using fun d => he (g d) d (by simp)
  exact ⟨⟨r,g,h,e,hh⟩⟩

theorem side (hc : 2*k ≤ c) : Nonempty (Side (Fin c) (Fin k)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × Bool) ≤ Fintype.card (Fin c) by simpa [mul_comm] using hc)
  exact ⟨⟨r⟩⟩

theorem frame {a : ℕ} (ha : 2*k ≤ a) (hb : 2*k ≤ b) :
    Nonempty (Frame (Fin a) (Fin b) (Fin k)) :=
  ⟨⟨(side ha).some,(side hb).some,
    ⟨fun i => (i.val : ℝ),fun i j he => Fin.ext (by change (i.val:ℝ) = j.val at he;exact_mod_cast he)⟩⟩⟩

end RankCompetition.TR05.Twin
