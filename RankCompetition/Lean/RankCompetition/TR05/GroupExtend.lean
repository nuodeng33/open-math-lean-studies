module

public import RankCompetition.TR05.GroupMinors

/-!
Extending a fixed injective block by free simple columns, and
retaining the rank on a simultaneous open set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group

variable {X D V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]
    {ι : Type*} {s : Finset ι} {T : D →ₗ[ℝ] V} {g : ι → V}

def adjoin (T : D →ₗ[ℝ] V) (s : Finset ι) (g : ι → V) :
    D × (s → ℝ) →ₗ[ℝ] V :=
  (T.comp (LinearMap.fst ℝ _ _)) +
    (Fintype.linearCombination ℝ (fun i : s => g i)).comp (LinearMap.snd ℝ _ _)

def Apart (T : D →ₗ[ℝ] V) (s : Finset ι) (g : ι → V) : Prop :=
  Function.Injective (adjoin T s g)

theorem adjoin_apply (T : D →ₗ[ℝ] V) (s : Finset ι) (g : ι → V)
    (u : D) (c : ι → ℝ) :
    adjoin T s g (u,fun i => c i) = T u + ∑ i ∈ s, c i • g i := by
  change T u + (∑ i : s, c i • g i) = _
  rw [sum_subtype s (fun _ => Iff.rfl) (fun i => c i • g i)]

theorem apart_iff : Apart T s g ↔
    ∀ u (c : ι → ℝ), T u + ∑ i ∈ s, c i • g i = 0 → u = 0 ∧ ∀ i ∈ s, c i = 0 := by
  rw [Apart,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro h u c he
    rw [← adjoin_apply] at he
    have hz := h _ he
    exact ⟨congrArg Prod.fst hz, fun i hi =>
      congrFun (congrArg Prod.snd hz) ⟨i,hi⟩⟩
  · rintro h ⟨u,w⟩ he
    let c (i : ι) := if hi : i ∈ s then w ⟨i,hi⟩ else 0
    have ec : (fun i : s => c i) = w := funext fun i => by simp [c]
    obtain ⟨hu,hc⟩ := h u c (by rw [← adjoin_apply,ec];exact he)
    exact Prod.ext hu (funext fun i => (congrFun ec i).symm.trans (hc i i.property))

theorem Apart.out (h : Apart T s g) {u : D} {c : ι → ℝ}
    (he : T u + ∑ i ∈ s, c i • g i = 0) : u = 0 ∧ ∀ i ∈ s, c i = 0 :=
  apart_iff.mp h u c he

theorem Apart.congr {g' : ι → V} (h : Apart T s g) (he : ∀ i ∈ s, g' i = g i) :
    Apart T s g' := by
  apply apart_iff.mpr
  intro u c hz
  apply apart_iff.mp h u c
  rw [← hz]
  congr 1
  exact sum_congr rfl (fun i hi => by rw [he i hi])

theorem Apart.add {i : ι} (hi : i ∉ s) (h : Apart T s g)
    (hout : g i ∉ (adjoin T s g).range) : Apart T (insert i s) g := by
  apply apart_iff.mpr
  intro u c he
  rw [sum_insert hi,add_left_comm,← adjoin_apply] at he
  have hc : c i = 0 := by
    by_contra hne
    apply hout
    apply ((adjoin T s g).range.smul_mem_iff hne).mp
    rw [eq_neg_of_add_eq_zero_left he]
    exact (adjoin T s g).range.neg_mem (LinearMap.mem_range_self _ _)
  rw [hc,zero_smul,zero_add,adjoin_apply] at he
  obtain ⟨hu,hv⟩ := h.out he
  refine ⟨hu,fun k hk => ?_⟩
  rcases mem_insert.mp hk with rfl|hk
  · exact hc
  exact hv _ hk

theorem adjoin_congr {g' : ι → V} (T : D →ₗ[ℝ] V) (he : ∀ i ∈ s, g' i = g i) :
    adjoin T s g' = adjoin T s g := by
  have h : (fun i : s => g' i) = fun i : s => g i := funext fun i => he _ i.property
  unfold adjoin
  rw [h]

/-- No fixed list of simple vectors is needed. Spanning suffices. -/
theorem free_points [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]
    {A : Type*} [Nonempty A] (f : A → V)
    (hf : Submodule.span ℝ (Set.range f) = ⊤)
    (h : Function.Injective T) (hd : finrank ℝ D + s.card ≤ finrank ℝ V) :
    ∃ x : ι → A, Apart T s (f ∘ x) := by
  induction s using Finset.induction with
  | empty =>
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨fun _ => a,apart_iff.mpr ?_⟩
    intro u c he
    simp only [sum_empty,add_zero] at he
    exact ⟨h (he.trans (map_zero T).symm),fun i hi => False.elim (notMem_empty i hi)⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hd
    obtain ⟨x,hx⟩ := ih (by omega)
    let L := adjoin T s (f ∘ x)
    have hL := L.finrank_range_le
    rw [finrank_prod,finrank_pi,Fintype.card_coe] at hL
    have ho : ∃ a, f a ∉ L.range := by
      by_contra! ht
      have he : Submodule.span ℝ (Set.range f) ≤ L.range :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr ht)
      rw [hf] at he
      rw [top_le_iff.mp he] at hL
      simp at hL
      omega
    obtain ⟨a,ha⟩ := ho
    let y := Function.update x i a
    have hy (j : ι) (hj : j ∈ s) : (f ∘ y) j = (f ∘ x) j := by
      have hj' : j ≠ i := ne_of_mem_of_not_mem hj hi
      simp [y,hj']
    refine ⟨y,(hx.congr hy).add hi ?_⟩
    rw [adjoin_congr T hy]
    simpa only [Function.comp_apply,y,Function.update_self] using ha

theorem general_apart [FiniteDimensional ℝ D] {L : X → D →ₗ[ℝ] V}
    {f : X → ι → V} {a : X} (hl : ∀ u, PMap (fun x => L x u))
    (hf : ∀ i, PMap (fun x => f x i)) (h : Apart (L a) s (f a)) :
    General (fun x => Apart (L x) s (f x)) := by
  apply general_injective (T:=fun x => adjoin (L x) s (f x)) _ h
  intro z
  change PMap (fun x => L x z.1 + ∑ i : s, z.2 i • f x i)
  exact (hl _).add (PMap.sum _ (z:=fun (i : s) x => z.2 i • f x i) fun i _ =>
    PMap.smul (.const _) (hf _))

end RankCompetition.TR05.Group
