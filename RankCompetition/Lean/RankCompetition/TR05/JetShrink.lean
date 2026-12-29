module

public import RankCompetition.TR05.JetIndependent

/-!
Keeping one block of length at least two and truncating or discarding arbitrary other blocks yields full witnesses at every smaller nontrivial rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {I K Q : Type} [Fintype I] {b : I → ℕ} {r : ℕ}

theorem reserve {i : I} (hi : 2 ≤ b i) (hr : 2 ≤ r) (hb : r ≤ ∑ j, b j) :
    ∃ c : I → ℕ, (∀ j, c j ≤ b j) ∧ 2 ≤ c i ∧ ∑ j, c j = r := by
  induction r,hr using Nat.le_induction with
  | base =>
    refine ⟨fun j => if i = j then 2 else 0,fun j => ?_,by simp,by simp⟩
    dsimp only
    split
    · next he => exact he ▸ hi
    · exact Nat.zero_le _
  | succ m _ ih =>
    obtain ⟨c,hc,hi',hs⟩ := ih (by omega)
    have hu : ∃ k, c k < b k := by
      by_contra! h
      have hl := sum_le_sum (s:=univ) (fun k _ => h k)
      omega
    obtain ⟨k,hk⟩ := hu
    refine ⟨fun j => c j + if k = j then 1 else 0,fun j => ?_,by dsimp;omega,?_⟩
    · dsimp only
      split
      · next he => subst j;omega
      · simpa using hc j
    · simp [sum_add_distrib,hs]

theorem keep (hr : 2 ≤ r) (hb : r ≤ ∑ j, b j)
    (hm : Fintype.card I < ∑ j, b j) :
    ∃ (S : Finset I) (c : S → ℕ), (∀ j, 0 < c j) ∧ (∀ j, c j ≤ b j) ∧
      ∑ j, c j = r ∧ Fintype.card S < r := by
  have h : ∃ i, 2 ≤ b i := by
    by_contra! he
    have hh := sum_le_sum (s:=univ) (fun k _ => show b k ≤ 1 from by have := he k; omega)
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hh
    omega
  obtain ⟨i,hi⟩ := h
  obtain ⟨c,hc,hci,hs⟩ := reserve hi hr hb
  let S := univ.filter (fun j => 0 < c j)
  have hm' (j : S) : 0 < c j := (mem_filter.mp j.property).2
  have hs' : ∑ j : S, c j = r := by
    rw [← hs,← sum_subtype S (fun _ => Iff.rfl) c]
    refine sum_subset (subset_univ _) ?_
    intro k _ hk
    simp [S] at hk
    exact hk
  refine ⟨S,fun j => c j,hm',fun j => hc _,hs',?_⟩
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have he := sum_lt_sum (s:=univ) (f:=fun _ : S => 1) (g:=fun j => c j)
    (fun k _ => hm' k) ⟨⟨i,hi'⟩,mem_univ _, hci⟩
  rw [hs'] at he
  simpa using he

theorem shrink [DecidableEq K] [Fintype K] [Fintype Q] (H : Chart K Q)
    (hb : ∀ j, 0 < b j) (hr : 2 ≤ r) (h : r ≤ ∑ j, b j)
    (hm : Fintype.card I < ∑ j, b j)
    (ha : Attains (radialMask H) b ((∑ i, b i)*Fintype.card K + Fintype.card I)) :
    ∃ (S : Finset I) (c : S → ℕ), (∀ j, 0 < c j) ∧ (∑ j, c j = r) ∧
      Fintype.card S < r ∧ Attains (radialMask H) c (r*Fintype.card K + Fintype.card S) := by
  obtain ⟨S,c,hc,hc',hs,hh⟩ := keep hr h hm
  refine ⟨S,c,hc,hs,hh,?_⟩
  have hf := ((frame_iff H hb).mpr ha).restrict (Function.Embedding.subtype (· ∈ S)) hc'
  simpa only [hs] using (frame_iff H hc).mp hf

end RankCompetition.TR05.Jet
