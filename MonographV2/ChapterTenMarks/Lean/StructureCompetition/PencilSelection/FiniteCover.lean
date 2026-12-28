module

public import StructureCompetition.PencilSelection.Arcs

/-!
# Finite analytic selections for the restored pencil

PENCIL-SELECTION.md §3. On each enlarged arc exhibit the two
actual products, the unchanged direction and one six-gate program
with the four original prefix gates. All bounds are simultaneous
for the finite cover, for each prescribed lower separation bound.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def FiniteArcs (P : Prefix) (F G : ℝ[X]) (R : ℝ) : Prop :=
  ∃ (B : ℝ) (T : Bool → Finset ℝ) (r : Bool → ℝ → ℝ) (g : Bool → ℝ → ℝ → Selection),
    0 < B ∧
    (∀ v : Pair, v ≠ 0 → ∃ j, ∃ c ∈ T j, ∃ t k : ℝ,
      |t-c| ≤ r j c ∧ k ≠ 0 ∧ v = k • arcPoint j t) ∧
    ∀ j, ∀ c ∈ T j, 0 < r j c ∧ ∀ t, |t-c| < 2*r j c →
      let s := g j c t
      SelectsAt P F G R (arcPoint j t) s ∧ AnalyticSelection (g j c) t ∧
      WithinBound F G B s ∧ Program initial 6 (P.plane s.p.prod s.q.prod) ∧
      C (arcPoint j t).1*F+C (arcPoint j t).2*G ∈ P.plane s.p.prod s.q.prod ∧
      (∀ n : ℕ, 7 ≤ n → (F+s.d).coeff n = F.coeff n ∧ (G+s.e).coeff n = G.coeff n)

variable {P : Prefix} {F G w : ℝ[X]} {R : ℝ}

theorem TwoRules.arcs (h : TwoRules P F G R) : FiniteArcs P F G R := by
  obtain ⟨B,hB,U,f,hf,hc⟩ := h
  choose T r i hi ht using compact_arcs U (fun i => (hf i).opens) hc
  refine ⟨B,T,r,fun j c => f (i j c) ∘ arcPoint j,hB,?_,?_⟩
  · intro v hv
    obtain ⟨j,t,k,h₁,h₂,h₃⟩ := arcPoint_cover hv
    obtain ⟨c,hc,hv⟩ := ht j t h₁
    exact ⟨j,c,hc,t,k,hv,h₂,h₃⟩
  intro j c _
  refine ⟨(hi j c).1,fun t ht => ?_⟩
  have hu := (hi j c).2 t ht
  have hs := (hf _).valid _ hu
  have ha := (hf _).regular _ hu
  exact ⟨hs,ha.comp (arcPoint_analytic j t),(hf _).bound _ hu,hs.program,hs.combination,hs.rows⟩

theorem original_mark {b t : ℝ} (hw : w ∈ P.V)
    (h : mark P (F+C b*G+w) G t) : mark P F G (t+b) := by
  obtain ⟨f,hf,g,hg,h₁,h₂,he⟩ := h
  refine ⟨f,hf,g,hg,h₁,h₂,?_⟩
  convert P.V.sub_mem he hw using 1
  rw [map_add]
  ring

theorem shifted_leading (hf : F.Monic) (hd : F.natDegree = 24)
    (he : G.natDegree = 20) (hw : w ∈ P.V) (b : ℝ) :
    (F+C b*G+w).Monic ∧ (F+C b*G+w).natDegree = 24 := by
  have hs : (C b*G+w).natDegree < F.natDegree := by
    rw [hd]
    apply (natDegree_add_le _ _).trans_lt
    exact max_lt ((natDegree_C_mul_le _ _).trans_lt (by rw [he]; decide))
      ((bounded_V _ _ hw).trans_lt (by decide))
  rw [add_assoc]
  exact ⟨hf.add_of_left (degree_lt_degree hs),(natDegree_add_eq_left_of_natDegree_lt hs).trans hd⟩

theorem restored_rules {D : Chart} {a c : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hc : GoodRoot D P c) (hne : a ≠ c)
    (hi : GoodInfinity D P) (hr : Realizes P F G D) (hw : w ∈ P.V)
    (hf : F.Monic) (hd : F.natDegree = 24) (hg : G.Monic) (he : G.natDegree = 20)
    (hu : ∀ x y, mark P F G x → mark P F G y → x = y) (b R : ℝ) :
    let F₀ := F+C b*G+w
    TwoRules P F₀ G R ∧ FiniteArcs P F₀ G R ∧ ¬ OnePositionRule P F₀ G := by
  obtain ⟨hm,h₀⟩ := shifted_leading hf hd he hw b
  have ht := shifted_two_rules hh ha hc hne hi hr hw b R
  refine ⟨ht,ht.arcs,one_position_impossible hm h₀ hg he ?_⟩
  intro x y hx hy
  exact add_right_cancel (hu _ _ (original_mark hw hx) (original_mark hw hy))

end
end StructureCompetition.PencilSelection
