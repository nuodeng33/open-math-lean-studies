import KSFullHalf
import KSFullHodge

namespace KSShear
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

theorem fixedFrame (u v : K) (h : u^2+v^2=1) :
    (four u v h).rotation (b K) (c K) = J 0 ∧
    (four u v h).plane (a K) = polar K ∧
    (four u v h).dot (b K) (b K) = 1 ∧
    (four u v h).dot (c K) (c K) = 1 ∧
    (four u v h).dot (b K) (c K) = 0 ∧
    (four u v h).dot (b K) (a K) = 0 ∧
    (four u v h).dot (c K) (a K) = 0 := by
  simp [KSClifford.System.rotation,KSClifford.System.plane,KSClifford.System.dot,
    KSClifford.System.vec,a,b,c,four,axes,J,polar,signature]

theorem commonHodge (u v : K) (h : u^2+v^2=1) :
    J (0:K) * J 0 = -1 ∧ J (0:K) * polar K = 1 ∧
    Pure₂ (J 0) (C K) ∧ Pure₂ (J 0) (polar K) ∧ Pure₄ (J 0) (four u v h).omega := by
  obtain ⟨j,p,_,_,orth,x,y⟩ := fixedFrame u v h
  refine ⟨jSquare _,metricFixed _,?_⟩
  rw [←j,←p]
  exact ⟨(four u v h).pureChi orth,(four u v h).purePlane orth _ x y,
    (four u v h).pureOmega orth⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

def achievesHodge (e : K) (f : View K → A K → A K) :=
  ∀ u v : K, ∀ h : u^2+v^2=1, ∀ M : A K, J 0 * M = M * J 0 →
     energy (truth u v h M - f (data u v h) M) ≤ e^2 * energy M

theorem twoTests (e : K) (f : View K → A K → A K) (h : achievesHodge e f) :
    let M := T (1:K) 0
    let B := f (data 1 0 (by simp)) M
    4 + energy (M - (2:K) • B) ≤ 16 * e^2 := by
  intro M B
  have a := h 1 0 (by simp) M (periodFixed _ _)
  have b := h 0 1 (by simp) M (periodFixed _ _)
  have hM : energy M = 4 := by simp [M,energyT]
  rw [oneView 0 1] at b
  change energy (truth (1:K) 0 _ (T 1 0) - B) ≤ _ at a
  change energy (truth (0:K) 1 _ (T 1 0) - B) ≤ _ at b
  rw [opposite.1,hM] at a
  rw [opposite.2,hM] at b
  have c := oppositeEnergy M B
  change energy (M-B) ≤ _ at a
  rw [hM] at c
  nlinarith

theorem zeroEnergy (M : A K) (h : energy M = 0) : M = 0 := by
  ext i j
  have e := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    sum_nonneg (fun b _ => sq_nonneg (M a b)))).mp h i (mem_univ _)
  have g := (sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (M i b))).mp e j (mem_univ _)
  exact sq_eq_zero_iff.mp g

theorem rigid (f : View K → A K → A K) (h : achievesHodge (1/2) f) :
    (2:K) • f (data 1 0 (by simp)) (T 1 0) = T 1 0 := by
  have a := twoTests _ _ h
  dsimp only at a
  have b := energyNonneg (T 1 0 - (2:K) • f (data 1 0 (by simp)) (T 1 0))
  exact (sub_eq_zero.mp (zeroEnergy _ (by nlinarith))).symm

theorem hodgeHalf (e : K) (he : 0 ≤ e) :
    (∃ f, achievesHodge e f) ↔ 1/2 ≤ e := by
  constructor
  · rintro ⟨f,h⟩
    have a := twoTests _ _ h
    dsimp only at a
    have b := energyNonneg (T 1 0 - (2:K) • f (data 1 0 (by simp)) (T 1 0))
    nlinarith
  · exact fun z => ⟨estimator,fun u v h M _ => upperHalf _ z u v h M⟩

end
end KSShear
