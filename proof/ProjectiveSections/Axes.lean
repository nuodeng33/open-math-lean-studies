module

public import ProjectiveSections.Rank

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open Module IsLocalRing

variable {K σ τ : Type} [Field K] [CharZero K] {S : Directions K}
  {v : σ → K} {y : τ → K}

def axes (v : σ → K) : Diff K →ₗ[K] (σ → K) where
  toFun d := fun i => d (v i)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def variation (S : Directions K) (v : σ → K) := finrank K ↥(S.map (axes v))

lemma variation_le [Fintype τ] {X : Type} [AddCommGroup X] [Module K X]
    (S : Directions K) (g : Diff K →ₗ[K] X)
    (y : τ → K) (detect : ∀ d ∈ S, (∀ j, d (y j) = 0) → g d = 0) :
    finrank K ↥(S.map g) ≤ Fintype.card τ := by
  apply (image_le S (axes y) g (fun d hd eq => detect d hd (congrFun eq))).trans
  exact (Submodule.finrank_le _).trans_eq (finrank_pi K)

lemma full_rank [Fintype σ] (hit : ∀ w : σ → K, ∃ d ∈ S, ∀ i, d (v i) = w i) :
    variation S v = Fintype.card σ := by
  have eq : S.map (axes v) = ⊤ := by
    apply eq_top_iff.mpr
    intro w _
    obtain ⟨d,hd,hw⟩ := hit w
    exact ⟨d,hd,funext hw⟩
  rw [variation,eq,finrank_top,finrank_pi]

variable {O : ValuationSubring K} {H : Finset K} {d : Diff K}

lemma Cover.detects [Finite σ] (h : Cover (forms O S v) (nullIdeal O S) H)
    (hd : d ∈ S) (seen : ∀ a ∈ H, d a = 0) : ∀ i, d (v i) = 0 := by
  let R := baseRing O S
  have fix : ∀ c ∈ R, d c = 0 := fun _ hc => hc.2 d hd
  have zero : ∀ u ∈ span R (H : Set K), d u = 0 := holds fix seen
  have cut := ProjectiveSections.reduced (x := v) rfl (local_base O S) h
  exact fun i => forced fix zero (fg_span (Set.finite_range v)) cut
    (subset_span (Set.mem_range_self i))

lemma Cover.rank [Finite σ] (h : Cover (forms O S v) (nullIdeal O S) H) :
    variation S v ≤ H.card := by
  classical
  rw [←Fintype.card_coe H]
  refine variation_le S (axes v) (fun i : H => i.val) ?_
  exact fun _ hd seen => funext (h.detects hd (fun i hi => seen ⟨i,hi⟩))

end
end MultiplicationBudget.ProjectiveSections
