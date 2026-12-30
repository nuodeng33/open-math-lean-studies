import KSFullRatTangent

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

variable {P : M32} {Z : KSFull.Mat}
variable {I : Type} [Fintype I] (F : I → KSFull.Mat) (q : I → ℚ)

theorem tangentToTensor (p : ∀ i, atPoint P (overR (F i)))
    (m : ∀ x : Base, ∀ w : Fin 4 → P.TV x,
      ∑ i, (q i:ℝ) * wedgeHalf P (F i) x w = P.formAt x w) :
    (∑ i, (q i:ℝ) • sq4 (overR (F i))) = zL ℝ := by
  funext a b c d
  let r (j : C) := P.vectorAt 0 (lattice (unitCoord j))
  let w := ![r a,r b,r c,r d]
  have s := m (P.exp 0) w
  have k := fun i => wedgeValue (p i) (P.exp 0) w
  change _ = read₄ (zL ℝ) (P.realAt (P.exp 0) (w 0)) (P.realAt (P.exp 0) (w 1))
     (P.realAt (P.exp 0) (w 2)) (P.realAt (P.exp 0) (w 3)) at s
  simp only [k] at s
  simp [w,r,P.recover,onCoordinates] at s
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact s

def realized (P : M32) (c : ℚ → Prop) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (Z : I → KSFull.Mat) (g : I → ℚ),
    (∀ i, withConnection P (Z i) ∧ c (g i)) ∧ (∃ i, Z i ≠ 0) ∧
    ∀ x : Base, ∀ w : Fin 4 → P.TV x,
     (∑ i, (g i:ℝ) * wedgeHalf P (Z i) x w) = P.formAt x w

theorem withConnection.atPoint (h : withConnection P Z) : KSGram.atPoint P (overR Z) := by
  obtain ⟨p,_⟩ := h.1
  exact p

theorem realizedIff (P : M32) (c : ℚ → Prop) :
    realized P c ↔ bySquares (atPoint P) c := by
  constructor
  · rintro ⟨I,inst,Z,g,h,_,e⟩
    have a (i) := (h i).1.atPoint
    exact ⟨I,inst,fun i => overR (Z i),g,fun i => ⟨a i,⟨Z i,rfl⟩,(h i).2⟩,
      tangentToTensor Z g a e⟩
  intro t
  obtain ⟨I,inst,Z,g,h,k,e⟩ := (bundleProductIff P c).mpr t
  have a (i) := (h i).1.atPoint
  refine ⟨I,inst,Z,g,h,k,tensorToTangent _ _ a ?_⟩
  simpa only [fun i => normalize (a i) (0:P.Space)] using e 0

end
end KSGram
