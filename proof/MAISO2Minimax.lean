module

public import MAISO2Compatibility

@[expose] public section

/-! Theorem 2 at the paper's scalar rational tasks. The assumptions
used are just compact nonempty input slices collectively and continuity
of deterministic advantages in the CPT. The class need not be convex.
Neither shared policies, a bound on identification, nor a finite number of
real mixture tests are hypotheses. -/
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

def smoothRows (A : MatrixData K P W) :=
  ∀ i b j w, Continuous (fun x : Table (K i) => A i x b j w)

def varied (N : Family K) (A : MatrixData K P W) : Relation (ℝ × Policy (Ask P W)) K :=
  fun i => {z | z.2 ∈ N i ∧ legal A z.1.1 z.1.2 i z.2}

def floorSet (N : Family K) (A : MatrixData K P W) (δ : ℝ) : Set ℝ :=
  {t | ∃ C : Family K, active C ∧ small C ∧ C ≤ N ∧ D A C ≤ δ ∧ radius C = t}

def F (N : Family K) (A : MatrixData K P W) (δ : ℝ) := sSup (floorSet N A δ)

theorem values_eq [Nonempty B] [Nonempty P] (N : Family K) (A : MatrixData K P W)
    (δ : ℝ) : values (experiment N A δ) = floorSet N A δ := by
  ext t
  constructor
  · rintro ⟨C,ha,hs,hp,he⟩
    obtain ⟨hc,hd⟩ := (compatible_iff A N δ hs ha).mp hp
    exact ⟨C,ha,hs,hc,hd,he⟩
  · rintro ⟨C,ha,hs,hc,hd,he⟩
    exact ⟨C,ha,hs,(compatible_iff A N δ hs ha).mpr ⟨hc,hd⟩,he⟩

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype B] in
theorem varied_closed (hn : ∀ i, IsCompact (N i)) (hc : smoothRows A) (i : G) :
    IsClosed (varied N A i) := by
  let X := (ℝ × Policy (Ask P W)) × Table (K i)
  let V := fun (b : B) (t : tasks P) =>
    {z : X | r (advantage A b t.val i z.2) (responses z.1.2 b t) ≤ z.1.1}
  have hv (b : B) (t : tasks P) : IsClosed (V b t) := by
    have h (w : W b) : Continuous (fun z : X => advantage A b t.val i z.2 w) := by
      unfold advantage
      exact continuous_finsetSum _ (fun j _ =>
        continuous_const.mul ((hc i b j w).comp continuous_snd))
    have h' (w : W b) : Continuous (fun z : X => responses z.1.2 b t w) :=
      continuous_subtype_val.comp ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
    apply isClosed_le _ (continuous_fst.comp continuous_fst)
    unfold r
    exact continuous_finsetSum _ (fun w _ =>
      (continuous_const.max (h w)).sub ((h' w).mul (h w)))
  have he : varied N A i = (Prod.snd ⁻¹' N i) ∩ ⋂ b, ⋂ t, V b t := by
    ext z
    simp only [varied,legal,mem_setOf,mem_inter_iff,mem_preimage,mem_iInter,V]
    rfl
  rw [he]
  exact ((hn i).isClosed.preimage continuous_snd).inter
    (isClosed_iInter (fun b => isClosed_iInter (hv b)))

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype B] in
theorem closed_experiment (hn : ∀ i, IsCompact (N i)) (hc : smoothRows A) (δ : ℝ) (i : G) :
    IsClosed (experiment N A δ i) :=
  (varied_closed hn hc i).preimage
    (show Continuous (fun z : Policy (Ask P W) × Table (K i) => ((δ,z.1),z.2)) by fun_prop)

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype B] in
theorem possible (ha : active N) (A : MatrixData K P W) (hd : 0 ≤ δ) :
    viable (experiment N A δ) := by
  obtain ⟨i,x,hx⟩ := ha
  let π : Policy (Ask P W) := fun ⟨b,t,w⟩ =>
    ⟨best (advantage A b t.val i x) w,(best_mem _).1 w,(best_mem _).2 w⟩
  refine ⟨π,i,x,hx,?_⟩
  intro b t
  change r (advantage A b t.val i x) (best (advantage A b t.val i x)) ≤ δ
  rw [r_eq,base_best,sub_self]
  exact hd

theorem theorem2 [Nonempty G] [Nonempty B] [Nonempty P]
    (hn : ∀ i, IsCompact (N i)) (ha : active N) (hc : smoothRows A)
    (hd : 0 ≤ δ) :
    IsGreatest (floorSet N A δ) (F N A δ) ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2),
      (∀ n, F N A δ ≤ R (experiment N A δ) ζ n) ∧
      Tendsto (R (experiment N A δ) ζ) atTop (𝓝 (F N A δ)) := by
  have hs := closed_experiment hn hc δ
  have hv := possible ha A hd
  have he : F N A δ = floorValue (experiment N A δ) := by
    rw [F,floorValue,values_eq]
  rw [he,←values_eq]
  exact ⟨(floor_max hs hv).1,fun _ hz =>
    ⟨budget_lower hs hv hz,(risk_limit hs hv hz).2⟩⟩

#print axioms varied_closed
#print axioms possible
#print axioms theorem2

end
end MAIS.O2.Radius
