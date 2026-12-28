module
public import Ch4.PolynomialAvoid
public import StructureCompetition.RealProjection.Coordinates
public import StructureCompetition.IsolatedGaps.Exception
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section

/-! Euclidean sphere errors and removal of an exceptional polynomial.
The proper polynomial is recovered from the semialgebraic argument
in ordinary coefficient coordinates. The metric stays Euclidean. -/
namespace Ch6Upper.Plane56.ThinError
open Set Metric MultiplicationBudget.DropUnion MeasureTheory
open StructureCompetition.IsolatedGaps StructureCompetition.RealProjection
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 21000

variable {d : ℕ}

def peak (K : Set (AvoidEucl (d+1))) : ℝ :=
  sSup ((fun z => infDist z K) '' sphere 0 1)

theorem peak_attained (K : Set (AvoidEucl (d+1))) :
    ∃ x, ‖x‖ = 1 ∧ infDist x K = peak K ∧
      ∀ y, ‖y‖ = 1 → infDist y K ≤ peak K := by
  have hn : (sphere (0 : AvoidEucl (d+1)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn hn
    (lipschitz_infDist_pt K).continuous.continuousOn
  have top : IsGreatest ((fun z => infDist z K) '' sphere 0 1) (infDist x K) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  have he : peak K = infDist x K := top.csSup_eq
  refine ⟨x,by simpa only [mem_sphere,dist_zero_right] using hx,he.symm,?_⟩
  intro y hy
  rw [he]
  exact hm (by simpa only [mem_sphere,dist_zero_right] using hy)

theorem peak_nonneg (K : Set (AvoidEucl (d+1))) : 0 ≤ peak K := by
  obtain ⟨x,_,he,_⟩ := peak_attained K
  rw [←he]
  exact infDist_nonneg

theorem uniform_comparison (d D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S T : Set (AvoidEucl (d+1))) (p : MvPolynomial (Fin (d+1)) ℝ),
      p ≠ 0 → p.totalDegree ≤ D → 0 ∈ S → S ⊆ T → IsClosed T →
      (∀ (r : ℝ) x, 0 < r → x ∈ T → r • x ∈ T) →
      (∀ x ∈ T, x ∈ S ∨ MvPolynomial.eval (avoidDecode x) p = 0) →
      peak T ≤ peak S ∧ peak S ≤ C * peak T := by
  obtain ⟨C,hC,h⟩ := avoid_cone_comparison (d+1) D
  refine ⟨C,hC,?_⟩
  intro S T p hp hd hz sub hc hs ht
  obtain ⟨x,hx,he,hS⟩ := peak_attained S
  obtain ⟨y,hy,hf,hT⟩ := peak_attained T
  constructor
  · rw [←hf]
    exact (infDist_le_infDist_of_subset sub ⟨0,hz⟩).trans (hS y hy)
  · rw [←he]
    exact h S T p hp hd hz sub hc hs ht (peak T) (peak_nonneg T) hT x hx

def lift (S : Set (VectorAt d)) : Set (AvoidEucl (d+1)) := avoidDecode ⁻¹' S
def completed (S : Set (VectorAt d)) := closure (lift S)
def stable (S : Set (VectorAt d)) := ∀ (r : ℝ) x, 0 < r → x ∈ S → r • x ∈ S

theorem origin {S : Set (VectorAt d)} (ne : S.Nonempty) (hs : stable S) :
    0 ∈ completed S := by
  obtain ⟨v,hv⟩ := ne
  have hm : MapsTo (fun r : ℝ => r • avoidEncode v) (Ioi 0) (lift S) :=
    fun r hr => hs r v hr hv
  have ct : Continuous (fun r : ℝ => r • avoidEncode v) := by fun_prop
  have he : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_refl (0:ℝ))
  have key : (0:ℝ) • avoidEncode v ∈ closure (lift S) := hm.closure ct he
  rw [zero_smul] at key
  exact key

theorem stable_closed {S : Set (VectorAt d)} (hs : stable S) :
    ∀ (r : ℝ) x, 0 < r → x ∈ completed S → r • x ∈ completed S := by
  intro r x hr hx
  have hm : MapsTo (fun y => r • y) (lift S) (lift S) :=
    fun y hy => hs r (avoidDecode y) hr hy
  have ct : Continuous (fun y : AvoidEucl (d+1) => r • y) := by fun_prop
  exact hm.closure ct hx

theorem on_closed_difference {S T : Set (VectorAt d)}
    (thin : StructureCompetition.IsolatedGaps.Thin (T \ S)) :
    ∃ p : MvPolynomial (Fin (d+1)) ℝ, p ≠ 0 ∧
      ∀ z ∈ completed T, z ∈ completed S ∨ MvPolynomial.eval (avoidDecode z) p = 0 := by
  obtain ⟨f,hf,ha,hz⟩ := thin
  obtain ⟨p,hp⟩ := (coordinate_iff (Pi.basisFun ℝ (Fin (d+1))) f).mp hf
  have he (x : VectorAt d) : f x = MvPolynomial.eval x p := by
    simpa only [Module.Basis.coord_apply,Pi.basisFun_repr] using hp x
  have hn : p ≠ 0 := by
    obtain ⟨x,hx⟩ := ha.exists
    intro z
    exact hx (by rw [he,z,map_zero])
  refine ⟨p,hn,?_⟩
  have sub : lift T ⊆ lift S ∪ lift (T \ S) := by
    intro y hy
    by_cases m : avoidDecode y ∈ S
    · exact Or.inl m
    · exact Or.inr ⟨hy,m⟩
  have le := closure_mono sub
  rw [closure_union] at le
  intro z h
  rcases le h with hs|ht
  · exact Or.inl hs
  have hl : LipschitzWith 1 (avoidDecode (n:=d+1)) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      simpa only [NNReal.coe_one,one_mul] using avoid_decode_dist u v
  have hm : MapsTo avoidDecode (lift (T \ S)) (T \ S) := fun _ h => h
  right
  rw [←he]
  exact hz _ (hm.closure hl.continuous ht)

theorem compare {S T : Set (VectorAt d)} (ne : S.Nonempty)
    (hs : stable S) (ht : stable T) (sub : S ⊆ T)
    (thin : StructureCompetition.IsolatedGaps.Thin (T \ S)) :
    ∃ C : ℝ, 0 < C ∧ peak (completed T) ≤ peak (completed S) ∧
      peak (completed S) ≤ C * peak (completed T) := by
  obtain ⟨p,hp,hh⟩ := on_closed_difference thin
  obtain ⟨C,hC,bound⟩ := uniform_comparison d p.totalDegree
  exact ⟨C,hC,bound _ _ p hp le_rfl (origin ne hs) (closure_mono (preimage_mono sub))
    isClosed_closure (stable_closed ht) hh⟩

#print axioms peak_attained
#print axioms uniform_comparison
#print axioms on_closed_difference
#print axioms compare
end
end Ch6Upper.Plane56.ThinError
