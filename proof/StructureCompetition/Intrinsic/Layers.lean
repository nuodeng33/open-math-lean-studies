module

public import StructureCompetition.Intrinsic.Reach

/-! The positive part and every intermediate set have connected vertical fibers. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
open RealProjection SemiGeometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι} {S : Set E} {k : ℕ}

def layer (c : HeightRule E ι) (k : ℕ) :=
  {z : E × ℝ | z.2 ∈ c.vertical k z.1 ∧ 0 < z.2}

def Represents (c : HeightRule E ι) (k : ℕ) (T : Set (E × ℝ)) :=
  layer c k ⊆ T ∧ ∀ z ∈ T, z.1 ∈ c.domain ∧ z.2 ∈ c.vertical k z.1

variable {T : Set (E × ℝ)} {x : E} {s t : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma layer_mono {j : ℕ} (le : k ≤ j) : layer c k ⊆ layer c j := by
  rintro z ⟨⟨h,hz⟩,hp⟩
  exact ⟨⟨h,fun i => (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (c.nh i z.1) (c.cap i z.1) le) hp.le).trans (hz i)⟩,hp⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Represents.interval (h : Represents c k T) (x : E) :
    OrdConnected {t : ℝ | (x,t) ∈ T} := by
  constructor
  intro a ha b hb t ht
  obtain h0|h0 := ((h.2 _ ha).2.1.1.trans ht.1).eq_or_lt
  · have he := le_antisymm ht.1 (h0.symm.trans_le (h.2 _ ha).2.1.1)
    exact he ▸ ha
  exact h.1 ⟨c.vertical_lower k (h.2 _ hb).2 h0.le ht.2,h0⟩

variable {Z : Type} [TopologicalSpace Z] [TotallyDisconnectedSpace Z] {g : E × ℝ → Z}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Represents.constant (h : Represents c k T) (hg : ContinuousOn g T)
    (hs : (x,s) ∈ T) (ht : (x,t) ∈ T) : g (x,s) = g (x,t) := by
  have hc := (convex_iff_ordConnected.mpr (h.interval x)).isPreconnected
  have hcomp : ContinuousOn (fun t => g (x,t)) {t | (x,t) ∈ T} :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
  exact (hc.image _ hcomp).subsingleton ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩

variable [Finite ι]

lemma layer_semi (h : Definable c) (k : ℕ) : Semi (fun z => z ∈ layer c k) :=
  (levels_semi h k).and (PMap.snd.scalar.positive)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma layer_image (h : 0 < k) : Prod.fst '' layer c k = c.domain := by
  ext x
  rw [levels_domain h]
  exact ⟨fun ⟨⟨_,s⟩,⟨a,b⟩,rfl⟩ => ⟨s,b,a⟩,fun ⟨s,b,a⟩ => ⟨(x,s),⟨a,b⟩,rfl⟩⟩

end Contact

end
end StructureCompetition.Intrinsic
