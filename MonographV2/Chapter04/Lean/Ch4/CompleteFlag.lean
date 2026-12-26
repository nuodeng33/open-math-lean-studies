import Ch4.FlagTerminal

/-! Chapter 4 §4.7, the complete degree-dropping flag. In each shape one
inverse branch works for every prefix and for the terminal output. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open Polynomial Set Metric Filter Topology MatrixCertificates.Dyadic
noncomputable section

def initialIsomorphisms (s : Rank32.Shape) (p : Fin 35 → ℝ) : Prop :=
  ∀ i : Fin 6, Function.Bijective
    (fun f : prefixSpace s p (n:=i.val+2) (by omega) => initialRows (i.val+2) f.val)

theorem iso_of_rows {s : Rank32.Shape} {p : Fin 35 → ℝ} (h : allInitialRows s p) :
    initialIsomorphisms s p := fun i => isomorphism (h i).1

theorem certified_center (s : Rank32.Shape) :
    ∃ (d : Cubic32.Box) (w : V 33) (e : V 33 ≃L[ℝ] V 33),
      HasStrictFDerivAt (chart s d) (e : V 33 →L[ℝ] V 33) w ∧
      Rank32.wire s (fun j => C (Cubic32.par d w j)) X = X^32 + X^31 ∧
      initialIsomorphisms s (Cubic32.par d w) := by
  obtain ⟨d,δ,G,hδ,hG⟩ := three_regular_branches s
  obtain ⟨hb,h⟩ := hG center (mem_ball_self hδ)
  obtain ⟨e,he,_⟩ := hb.2.2
  let p := Cubic32.par d (G center)
  refine ⟨d,G center,e,he,?_,iso_of_rows h⟩
  refine coefficient_ext _ _ ?_ (Rank32.wire_degree s p) ?_
  · intro i
    have hu := (chartShape_actual s p i).symm.trans (congrFun hb.2.1 i)
    rw [hu,center,coeff_add,coeff_X_pow,coeff_X_pow]
    by_cases h31 : i.val=31
    · simp [h31]
    by_cases h32 : i.val=32 <;> simp [h32,h31]
  intro k hk
  rw [coeff_add,coeff_X_pow,coeff_X_pow]
  simp [show k ≠ 32 by omega,show k ≠ 31 by omega]

def spaceLimit (W : ℝ → Submodule ℝ E32) (W₀ : Submodule ℝ E32) : Prop :=
  ∃ (Q : ℝ → Square) (Q₀ : Square),
    (∀ᶠ t in 𝓝[≠] (0:ℝ), projectsOnto (Q t) (W t)) ∧
    Tendsto Q (𝓝[≠] (0:ℝ)) (𝓝 Q₀) ∧ projectsOnto Q₀ W₀

theorem select_basis {s : Rank32.Shape} {p : ℝ → Fin 35 → ℝ}
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), allInitialRows s (p t)) (i : Fin 6) :
    ∃ U : ℝ → Fin (i.val+2) → ℝ[X],
      ∀ᶠ t in 𝓝[≠] (0:ℝ), boundedBasis s (p t) (by omega) (U t) := by
  have hall : ∀ t, ∃ U : Fin (i.val+2) → ℝ[X],
      allInitialRows s (p t) → boundedBasis s (p t) (by omega) U := by
    intro t
    by_cases ht : allInitialRows s (p t)
    · obtain ⟨U,hU⟩ := (ht i).2
      exact ⟨U,fun _ => hU⟩
    exact ⟨0,fun h' => (ht h').elim⟩
  choose U hU using hall
  exact ⟨U,h.mono fun t ht => hU t ht⟩

theorem preceding_limits {s : Rank32.Shape} {p : ℝ → Fin 35 → ℝ}
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), allInitialRows s (p t)) (i : Fin 6) :
    spaceLimit
      (fun t => rowsSpace s (dilateWireParams s t⁻¹ (p t)) (n:=i.val+2) (by omega))
      (monomials (i.val+2)) := by
  obtain ⟨U,hU⟩ := select_basis h i
  exact ⟨_,_,flag_convergence hU⟩

theorem complete_flag (s : Rank32.Shape) {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree=31) :
    ∃ (d : Cubic32.Box) (G : V 33 → V 33),
      let p : ℝ → Fin 35 → ℝ := fun t => Cubic32.par d (G (curve P t))
      let q := fun t : ℝ => dilateWireParams s t⁻¹ (p t)
      (∀ᶠ t in 𝓝 (0:ℝ), branch s d G (curve P t) ∧ initialIsomorphisms s (p t)) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℝ),
        Rank32.wire s (fun j => C (p t j)) X = target P t ∧
        (t^31)⁻¹ • (Rank32.wire s (fun j => C (p t j)) X).comp (C t * X) =
          P + C t * X^32) ∧
      (∀ i : Fin 6, spaceLimit (fun t => rowsSpace s (q t) (n:=i.val+2) (by omega))
        (monomials (i.val+2))) ∧
      spaceLimit (fun t => finalSpace s (q t)) (DegreeDrop.plane (polyToE32 P)) := by
  obtain ⟨d,G,h,hw⟩ := actual_inverse_path s hP hd
  refine ⟨d,G,?_⟩
  intro p q
  have hi : ∀ᶠ t in 𝓝[≠] (0:ℝ), allInitialRows s (p t) :=
    (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.2
  refine ⟨h.mono fun _ ht => ⟨ht.1,iso_of_rows ht.2⟩,hw,preceding_limits hi,?_⟩
  obtain ⟨U,hU⟩ := select_basis hi 5
  exact ⟨_,_,final_limit hP hd hU (hw.mono fun _ h' => h'.1)⟩

#print axioms initialIsomorphisms
#print axioms iso_of_rows
#print axioms certified_center
#print axioms spaceLimit
#print axioms select_basis
#print axioms preceding_limits
#print axioms complete_flag
end
end MultiplicationBudget.DropUnion.LowFlags
