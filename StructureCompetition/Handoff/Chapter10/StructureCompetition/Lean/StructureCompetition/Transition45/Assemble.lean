module

public import StructureCompetition.Transition45.SevenTests

/-! Construct the wall functions and analytic regular or folded branches from the seven tests. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : P} {a : X} {F : P × X → Y} {w : P → ℝ}
    {A : X ≃L[ℝ] Track × ℝ} {B : Y ≃L[ℝ] Track × ℝ}
    {s : Bool → P → Track × ℝ}
variable {G : Set (P × X)} {α β : X →L[ℝ] ℝ} {y : Site → X} {N : Fin 4 → P → ℝ}
    {b : ∀ i, Tag i → P → X} {W : P → Shape}

def discMap (α β : X →L[ℝ] ℝ) (z : P × X) := discrim α β z.2

theorem rows_of_wall (h : AnalyticAt ℝ W p) (j : Fin 4) (q : P) :
    fderiv ℝ W p q j = fderiv ℝ (fun z => W z j) p q := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j
  have eq := (L.hasFDerivAt.comp p h.hasStrictFDerivAt.hasFDerivAt).fderiv
  change _ = fderiv ℝ (L ∘ W) p q
  rw [eq]
  rfl

theorem SevenTests.assemble [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]
    (h : SevenTests F G α β p y N) :
    ∃ (W : P → Shape) (b : ∀ i, Tag i → P → X) (d : Shape),
      SevenData F G (discMap α β) p y W b ∧ (∀ i, d i ≠ 0) ∧
      ∀ q i, fderiv ℝ W p q i = d i * N i q := by
  choose r hr hb using fun i => (h.regular i).inverse
  choose w s d hs ne row using fun j => (h.mixed_test j).branches
  let c := r (.inr ())
  let D := discrim α β ∘ c
  let V := fourWalls D w
  have data : SevenData F G (discMap α β) p y V (sevenBranches r s) := by
    refine ⟨h.separate,fun i => ⟨hr i,hb i⟩,h.ordinary_guard,h.contact_guard,?_,?_,?_,
      h.mixed_guard,?_⟩
    · funext q
      simp [V,fourWalls,D,c,discMap,sevenBranches,contactSite]
    · exact discrim_at_zero α β h.double_zero.1 h.double_zero.2
    · exact (discrim_analytic α β _).comp_of_eq analyticAt_snd rfl
    intro j
    have eq : (fun q => V q j.succ) = w j := by funext q;simp [V,fourWalls]
    rw [eq]
    exact hs j
  refine ⟨V,_,Fin.cons (-4) d,data,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num
    simpa using ne j
  intro q i
  rw [rows_of_wall data.analytic]
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [V,fourWalls,Fin.cons_zero] using h.contact_row (hr (.inr ())) (hb (.inr ())) q
  simpa only [V,fourWalls,Fin.cons_succ] using row j q

end
end StructureCompetition.Transition45
