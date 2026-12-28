import Chapter10SelectExhaust

/-! Exhaustion of compact parameter ranges under simultaneous perturbations of table, shape and target. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four
open Radial (arm degreeAt Incidence)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 2500000


open Transition45 (centralShape)
abbrev Inputs := TableEntries × Active × ℝ

private def keep (U : Set Marks45.Chart) :=
  U ∩ {a | Strict a} ∩ {a | a.1 0 ≠ 0}

private def admissible (U : Set Marks45.Chart) : Set (Inputs × Marks45.Chart) :=
  {p | model p.1.1 p.2 ≠ p.1.2.1} ∪
  {p | p.1.2.2 < min (dist (shape 0 p.2) centralShape)
      (dist (shape p.1.1 p.2) centralShape)} ∪
  {p | p.2 ∈ keep U}

private theorem admissible_open {U : Set Marks45.Chart} (o : IsOpen U) :
    IsOpen (admissible U) := by
  have hc : Continuous (fun p : Inputs × Marks45.Chart => (p.1.1,p.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have hf : Continuous (fun p : Inputs × Marks45.Chart => ((0 : TableEntries),p.2)) :=
    continuous_const.prodMk continuous_snd
  have hm := model_smooth.continuous.comp hc
  have hs := shape_smooth.continuous.comp hc
  have h₀ := shape_smooth.continuous.comp hf
  have hp : IsOpen {a : Marks45.Chart | a.1 0 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  exact ((isOpen_ne_fun hm continuous_fst.snd.fst).union (isOpen_lt continuous_fst.snd.snd
    ((h₀.dist continuous_const).min (hs.dist continuous_const)))).union
    (((o.inter strict_open).inter hp).preimage continuous_snd)

/-- No root on the compact range is assumed regular, physical, bounded away
from the boundary, or legal. The only chart restriction is a positive gap. -/
theorem compact_exhaust (u : Config) (z : Roots) (r : AtRoot z)
    (I : Finset (Fin 3)) {t : ℝ} (ht : t ≠ 0)
    (eq : u.p = Selection.assign z.x0 (finitePos z) (Selection.mask I t))
    {K U : Set Marks45.Chart} (kc : IsCompact K) (kh : ∀ a ∈ K, 0 < discriminant a)
    (op : IsOpen U)
    (inc : ∀ v V : ℝ, v < V → membership z I v → membership z I V → chart u z.x0 v V ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p in 𝓝 ((0:TableEntries), nil (cubicTarget u z.x0)),
      ∀ a ∈ K, model p.1 a = p.2 →
        (dist (shape 0 a) centralShape ≤ ε ∨ dist (shape p.1 a) centralShape ≤ ε) →
        a ∈ U ∧ Strict a ∧ a.1 0 ≠ 0 := by
  let w := nil (cubicTarget u z.x0)
  let c : Inputs := (0,w,0)
  have center_ok : ({c} : Set Inputs) ×ˢ K ⊆ admissible U := by
    rintro ⟨p,a⟩ ⟨hp,ha⟩
    have e : p = c := hp
    subst p
    by_cases hm : model 0 a = w
    · by_cases h : shape 0 a = centralShape
      · have root : 0 < discriminant a ∧ shape 0 a = centralShape ∧
            model 0 a = nil (cubicTarget u z.x0) := ⟨kh a ha,h,hm⟩
        have hg := candidate_guard u z r I ht eq a root
        obtain ⟨v,V,hv,h₁,h₂,he⟩ := (full_iff u z r I ht eq a).mp root
        exact Or.inr ⟨⟨he.symm ▸ inc v V hv h₁ h₂,hg.2.1⟩,hg.1⟩
      exact Or.inl (Or.inr (lt_min (dist_pos.mpr h) (dist_pos.mpr h)))
    exact Or.inl (Or.inl hm)
  obtain ⟨A,B,ho,_,mA,mB,f⟩ :=
    generalized_tube_lemma isCompact_singleton kc (admissible_open op) center_ok
  have g : Continuous (fun q : (TableEntries × Active) × ℝ => (q.1.1,q.1.2,q.2)) := by fun_prop
  have nb := (ho.preimage g).mem_nhds
    (show ((0,w),0) ∈ _ from mA (mem_singleton c))
  obtain ⟨D,hD,L,hL,e⟩ := mem_nhds_prod_iff.mp nb
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨ε,hε,hεL⟩ := (pos.and ((eventually_mem_set.mpr hL).filter_mono
    nhdsWithin_le_nhds)).exists
  refine ⟨ε,hε,?_⟩
  filter_upwards [hD] with p hp
  intro a ha hm hs
  have pa : (p.1,p.2,ε) ∈ A := e (show (p,ε) ∈ D ×ˢ L from ⟨hp,hεL⟩)
  have hc := f (show ((p.1,p.2,ε),a) ∈ A ×ˢ B from ⟨pa,mB ha⟩)
  have h : a ∈ keep U := by
    refine hc.resolve_left ?_
    rintro (bad|bad)
    · exact bad hm
    change ε < min (dist (shape 0 a) centralShape) (dist (shape p.1 a) centralShape) at bad
    exact hs.elim (not_le.mpr (lt_min_iff.mp bad).1) (not_le.mpr (lt_min_iff.mp bad).2)
  exact ⟨h.1.1,h.1.2,h.2⟩

#print axioms compact_exhaust
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
