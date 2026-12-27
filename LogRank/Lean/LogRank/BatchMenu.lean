module

public import LogRank.BatchCriterion

/-!
When every tuple can choose its own common real setting, recover a
single finite menu for all original rows. This is a direct application
of the monograph's finite-cover theorem to actual real subspaces.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open Finset MvPolynomial
variable {X Y ι : Type} {f : X → Y → Bool} {r h n q d : ℕ}

/-- A single batch model fixed before any row is chosen. -/
def AllBatches (f : X → Y → Bool) (r h : ℕ) : Prop :=
  ∃ (c : Fin r → Y) (n q d p : ℕ)
    (B : Fin n → Matrix (Fin r) (Fin q) (MvPolynomial (Fin p) ℝ)),
    Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col) ∧
    (∀ i j l, (B i j l).totalDegree ≤ d) ∧ 0 < n ∧ q ≤ (r+1)/2 ∧
    batchBase r h n d ^ p ≤ (2^h)^n ∧
    ∀ v : Fin n → X, Ridge.Match (fun _ => rowCode f c) B v

theorem AllBatches.restrict {Z : Type} (hf : AllBatches f r h) (l : Z → X) :
    AllBatches (fun z => f (l z)) r h := by
  obtain ⟨c,n,q,d,p,B,hc,hd,hn,hq,hcost,hw⟩ := hf
  refine ⟨c,n,q,d,p,B,?_,hd,hn,hq,hcost,fun v => hw (l ∘ v)⟩
  have hh := congrArg (Submodule.map (LinearMap.funLeft ℝ ℝ l)) hc
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_span,← Set.range_comp] at hh
  exact hh

theorem AllBatches.fit [Fintype X] (hf : AllBatches f r h) : BatchFit f r h := by
  obtain ⟨c,n,q,d,p,B,hc,hd,hn,hq,hcost,hw⟩ := hf
  refine ⟨c,n,q,d,p,B,univ,hc,hd,hn,hq,hcost,?_,fun v _ => hw v⟩
  rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.two_pow_pos _) _)

theorem AllBatches.extracts [Fintype Y] (hf : AllBatches f r h) :
    Extracts (Thin f (shrink r)) (2^(2*h+2)) := by
  intro S
  by_cases hs : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨∅,le_rfl,by simp,thin_empty _ _⟩
  let _ := hs.to_subtype
  obtain ⟨U,hu,ht⟩ := (hf.restrict (Subtype.val : ↥S → X)).fit.strip
  refine ⟨ambient U,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_ambient.mp hx
    exact i.property
  · simpa only [stable_ambient_card,Fintype.card_coe] using hu
  let l (x : ↥(ambient U)) : ↥U :=
    ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
  have he (x : ↥(ambient U)) : (l x).val.val = x.val :=
    (mem_ambient.mp x.property).choose_spec.2
  have hi := rank_pullInputs (strip (fun z : ↥S => f z.val) U) l id
  simp only [strip,id_eq,he] at hi
  exact hi.trans ht

theorem AllBatches.menu [Fintype X] [Fintype Y] (hf : AllBatches f r h) :
    realMenuError f (shrink r) (2^(2*h+2)*((bitMatrix f).rank+1)) = 0 :=
  (realMenu_zero_iff f _ (by positivity)).mpr (hf.extracts.thin_library (Nat.two_pow_pos _))

end LogRank
