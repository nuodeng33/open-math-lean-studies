module

public import MAISO2Binary

@[expose] public section

/-! §4, finite budgets: right continuity at zero (and every nonnegative
tolerance). Countably many rational scalar queries give first countable
policy space; bounded convergence therefore applies even to arbitrary
private tapes. This avoids approximating a randomized adaptive experiment
by one with finitely supported randomization. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}

theorem rational_countable (P : Type) [Fintype P] : Countable (tasks P) := by
  have h : {p : P → ℝ | p ∈ stdSimplex ℝ P ∧ Rational p} ⊆
      range (fun f : P → ℚ => fun i => (f i:ℝ)) := by
    rintro p ⟨_,hp⟩
    choose f hf using hp
    exact ⟨f,funext hf⟩
  exact ((countable_range _).mono h).to_subtype

omit [Fintype G] in
theorem Plan.continuous [Countable Q] {g : Payoff Q K} {n : ℕ}
    (h : Plan Q K ζ n g) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (i : G) :
    Continuous (fun z : Policy Q × Table (K i) => g z.1 i z.2) := by
  induction h with
  | stop _ μ => exact (E_continuous μ i).comp continuous_snd
  | ask q _ _ hl hr =>
    have hc : Continuous (fun z : Policy Q × Table (K i) => freqAt ζ z.1 q) :=
      continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply q).comp continuous_fst)))
    exact ((continuous_const.sub hc).mul hl).add (hc.mul hr)
  | tape μ g hg hi ih =>
    refine continuous_of_dominated (μ:=μ) (bound:=fun _ => (1:ℝ))
      (F:=fun z : Policy Q × Table (K i) => fun w => g w z.1 i z.2)
      (fun z => (hi z.1 i z.2).aestronglyMeasurable) ?_ (integrable_const _)
      (Eventually.of_forall ih)
    intro z
    filter_upwards with w
    obtain ⟨hl,hu⟩ := (hg w).bounds hz z.1 i z.2
    rwa [Real.norm_eq_abs,abs_of_nonneg hl]

omit [Fintype B] in
theorem risk_mono (N : Family K) (ha : active N) (A : MatrixData K P W)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (n : ℕ) {e : ℝ} (hd : 0 ≤ δ) (he : δ ≤ e) :
    R (experiment N A δ) ζ n ≤ R (experiment N A e) ζ n := by
  letI : Nonempty G := ⟨ha.choose⟩
  refine le_csInf (ceil_nonempty _ _ _) ?_
  rintro t ⟨g,hg,h⟩
  exact csInf_le (ceil_bdd (possible ha A hd) hz n)
    (show t ∈ ceilings (experiment N A δ) ζ n from
      ⟨g,hg,fun π j x hx => h π j x ⟨hx.1,fun b t => (hx.2 b t).trans he⟩⟩)

theorem finite_right (hn : ∀ i, IsCompact (N i)) (ha : active N) (hc : smoothRows A)
    (hd : 0 ≤ δ) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (n : ℕ) :
    ContinuousWithinAt (fun e => R (experiment N A e) ζ n) (Ici δ) δ := by
  letI : Countable (tasks P) := rational_countable P
  letI : Countable (Ask P W) := by unfold Ask; infer_instance
  letI : Nonempty G := ⟨ha.choose⟩
  apply tendsto_order.mpr
  constructor
  · intro a ht
    filter_upwards [self_mem_nhdsWithin] with e he
    exact ht.trans_le (risk_mono N ha A hz n hd he)
  · intro t ht
    obtain ⟨a,⟨g,hg,hu⟩,hat⟩ := exists_lt_of_csInf_lt (ceil_nonempty _ _ _) ht
    obtain ⟨b,hab,hbt⟩ := exists_between hat
    let U := fun i => {e : ℝ | ∀ π x, (π,x) ∈ experiment N A e i → g π i x < b}
    have ho (i : G) : IsOpen (U i) := by
      let j := fun z : ℝ × (Policy (Ask P W) × Table (K i)) => ((z.1,z.2.1),z.2.2)
      let H := j ⁻¹' varied N A i ∩ {z | b ≤ g z.2.1 i z.2.2}
      have hh : IsClosed H :=
        ((varied_closed hn hc i).preimage (by unfold j; fun_prop)).inter
          (isClosed_le continuous_const ((hg.continuous hz i).comp continuous_snd))
      have he : U i = (Prod.fst '' H)ᶜ := by
        ext e
        constructor
        · rintro h ⟨⟨e,π,x⟩,⟨hx,ht⟩,rfl⟩
          exact (h π x hx).not_ge ht
        · intro h π x hx
          exact lt_of_not_ge (fun h' => h ⟨(e,π,x),⟨hx,h'⟩,rfl⟩)
      rw [he]
      exact (isClosedMap_fst_of_compactSpace _ hh).isOpen_compl
    have hm : (⋂ i, U i) ∈ 𝓝 δ :=
      (isOpen_iInter_of_finite ho).mem_nhds (mem_iInter.mpr
        (fun i π x hx => (hu π i x hx).trans_lt hab))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hm] with e he hgood
    exact lt_of_le_of_lt (csInf_le (ceil_bdd (possible ha A (hd.trans he)) hz n)
      (show b ∈ ceilings (experiment N A e) ζ n from
        ⟨g,hg,fun π i x hx => ((mem_iInter.mp hgood i) π x hx).le⟩)) hbt

#print axioms Plan.continuous
#print axioms finite_right

end
end MAIS.O2.Radius
