import ScalarGraph
import Mathlib.Data.Nat.Pairing
namespace MF01.General
open Set
noncomputable section
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def HasThinCover (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (Z : Set E) : Prop :=
  ∃ (g : ℕ → F → E) (s : ℕ → Set F), ThinCover g s Z

theorem hasThinCover_mono {Z W : Set E} (h : HasThinCover F W) (hZW : Z ⊆ W) :
    HasThinCover F Z := by
  obtain ⟨g,s,hg⟩ := h
  exact ⟨g,s,hg.1,hZW.trans hg.2⟩

theorem hasThinCover_iUnion {I : Type*} [Countable I] [Nonempty I] {Z : I → Set E}
    (h : ∀ i, HasThinCover F (Z i)) : HasThinCover F (⋃ i,Z i) := by
  classical
  choose g s hg using h
  obtain ⟨q,hq⟩ := countable_iff_exists_subset_range.mp (countable_univ : (univ : Set I).Countable)
  refine ⟨fun n => g (q (Nat.unpair n).1) (Nat.unpair n).2,
    fun n => s (q (Nat.unpair n).1) (Nat.unpair n).2,fun n => (hg _).1 _,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨n,rfl⟩ := hq (mem_univ i)
  obtain ⟨m,hm⟩ := mem_iUnion.mp ((hg (q n)).2 hi)
  refine mem_iUnion.mpr ⟨Nat.pair n m,?_⟩
  simpa only [Nat.unpair_pair] using hm

def scalarPair (F1 F2:P₀ × R3→ℝ) (j k:Fin 3) : Set (P₀ × R3 × R3) :=
  {w | (w.1,w.2.1)∈scalarReg F1 j ∧ (w.1,w.2.2)∈scalarReg F2 k}

/-- Two independent regular scalar equations, on the two separate vectors,
can share all earlier flags without losing the codimension-two bound. -/
theorem scalar_pair_cover {F1 F2 : P₀ × R3 → ℝ}
    (h1 : ContDiff ℝ 1 F1) (h2 : ContDiff ℝ 1 F2) (j k:Fin 3) :
    HasThinCover (P₀ × R2 × R2) (scalarPair F1 F2 j k) := by
  obtain ⟨ψ,s,hψ,hg1⟩ := scalarReg_graph h1 j
  obtain ⟨χ,t,hχ,hg2⟩ := scalarReg_graph h2 k
  let D : ℕ → Set (P₀ × R2 × R2) := fun n =>
    {w | (w.1,w.2.1)∈s (Nat.unpair n).1 ∧ (w.1,w.2.2)∈t (Nat.unpair n).2}
  let g : ℕ → (P₀ × R2 × R2) → P₀ × R3 × R3 := fun n w =>
    (w.1,insertCoord j (w.2.1,ψ (Nat.unpair n).1 (w.1,w.2.1)),
      insertCoord k (w.2.2,χ (Nat.unpair n).2 (w.1,w.2.2)))
  refine ⟨g,D,?_,?_⟩
  · intro n
    have hleft : DifferentiableOn ℝ (fun w : P₀ × R2 × R2 => ψ (Nat.unpair n).1 (w.1,w.2.1)) (D n) :=
      (hψ _).comp (by fun_prop) (fun _ hw => hw.1)
    have hright : DifferentiableOn ℝ (fun w : P₀ × R2 × R2 => χ (Nat.unpair n).2 (w.1,w.2.2)) (D n) :=
      (hχ _).comp (by fun_prop) (fun _ hw => hw.2)
    have hleft' := ((insertCoord_smooth j).differentiable one_ne_zero).differentiableOn.comp
      ((differentiable_fst.comp differentiable_snd).differentiableOn.prodMk hleft) (mapsTo_univ _ _)
    have hright' := ((insertCoord_smooth k).differentiable one_ne_zero).differentiableOn.comp
      ((differentiable_snd.comp differentiable_snd).differentiableOn.prodMk hright) (mapsTo_univ _ _)
    exact differentiable_fst.differentiableOn.prodMk (hleft'.prodMk hright')
  · rintro ⟨p,u,v⟩ ⟨hu,hv⟩
    obtain ⟨i,hi,hei⟩ := hg1 p u hu
    obtain ⟨l,hl,hel⟩ := hg2 p v hv
    refine mem_iUnion.mpr ⟨Nat.pair i l, ⟨(p,j.removeNth u,k.removeNth v), ?_,?_⟩⟩
    · simpa [D,Nat.unpair_pair] using And.intro hi hl
    · simp [g,Nat.unpair_pair,hei,hel,insertCoord_self]

theorem scalar_pair_dimension :
    Module.finrank ℝ (P₀ × R2 × R2) + 1 < Module.finrank ℝ (P₀ × R3 × R3) := by
  simp [Module.finrank_prod,R2,R3]

#print axioms scalar_pair_cover
#print axioms scalar_pair_dimension
end
end MF01.General
