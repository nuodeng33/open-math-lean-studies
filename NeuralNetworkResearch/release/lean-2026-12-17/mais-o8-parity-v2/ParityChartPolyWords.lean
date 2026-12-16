import ParityChartPolyGeom

/-! A closed weak projective partition can be folded at arbitrary finite
length. All positivity tests and itinerary words are retained. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

structure WeakBlocks (ι : Type) [Fintype ι] where
  box : Set Plane
  compact : IsCompact box
  convex : Convex ℝ box
  cell : ι → Set Plane
  subset : ∀ a, cell a ⊆ box
  closed : ∀ a, IsClosed (cell a)
  convexCell : ∀ a, Convex ℝ (cell a)
  unique : ∀ᵐ x : Plane ∂volume, ∀ a a', x∈cell a → x∈cell a' → a=a'
  mat : ι → (HPlane ≃L[ℝ] HPlane)
  positive : ∀ a x, x∈cell a → 0<projDen (mat a).toContinuousLinearMap x
  into : ∀ a, MapsTo (projMap (mat a).toContinuousLinearMap) (cell a) box

namespace WeakBlocks
variable {ι : Type} [Fintype ι] (Q : WeakBlocks ι)

def move (a : ι) : Plane → Plane := projMap (Q.mat a).toContinuousLinearMap

def wordMat : List ι → HPlane ≃L[ℝ] HPlane
  | [] => ContinuousLinearEquiv.refl ℝ HPlane
  | a::w => (Q.mat a).trans (wordMat w)

def wordCell : List ι → Set Plane
  | [] => Q.box
  | a::w => Q.cell a ∩ Q.move a ⁻¹' wordCell w

theorem wordCell_sub : ∀ w, Q.wordCell w ⊆ Q.box
  | [] => Subset.rfl
  | a::_ => fun _ hx => Q.subset a hx.1

theorem wordMat_pos : ∀ (w : List ι) x, x∈Q.wordCell w →
    0<projDen (Q.wordMat w).toContinuousLinearMap x
  | [],_,_ => zero_lt_one
  | a::w,x,hx => by
    change 0<projDen ((Q.wordMat w).toContinuousLinearMap.comp (Q.mat a).toContinuousLinearMap) x
    rw [proj_comp_den (Q.positive _ _ hx.1).ne']
    exact mul_pos (Q.positive _ _ hx.1) (wordMat_pos w _ hx.2)

theorem wordMat_map_cons (a : ι) (w : List ι) {x : Plane} (hx : x∈Q.wordCell (a::w)) :
    projMap (Q.wordMat (a::w)).toContinuousLinearMap x =
      projMap (Q.wordMat w).toContinuousLinearMap (Q.move a x) := by
  change projMap ((Q.wordMat w).toContinuousLinearMap.comp (Q.mat a).toContinuousLinearMap) x = _
  exact proj_comp_map (Q.positive _ _ hx.1).ne' (Q.wordMat_pos w _ hx.2).ne'

theorem wordMat_into : ∀ w, MapsTo (projMap (Q.wordMat w).toContinuousLinearMap)
    (Q.wordCell w) Q.box
  | [],x,hx => by simpa [wordMat,projMap,projDen,projNum,hpoint] using hx
  | a::w,x,hx => by rw [Q.wordMat_map_cons a w hx]; exact wordMat_into w hx.2

theorem wordCell_closed : ∀ w, IsClosed (Q.wordCell w)
  | [] => Q.compact.isClosed
  | a::w =>
    (show ContinuousOn (Q.move a) (Q.cell a) from fun x hx =>
      (proj_analytic _ (Q.positive a x hx).ne').continuousAt.continuousWithinAt)
    |>.preimage_isClosed_of_isClosed (Q.closed a) (wordCell_closed w)

theorem wordCell_convex : ∀ w, Convex ℝ (Q.wordCell w)
  | [] => Q.convex
  | a::w => proj_pullback_convex (Q.convexCell a) (wordCell_convex w) (Q.positive a)

theorem wordCell_ae_unique (k : ℕ) :
    ∀ᵐ x : Plane ∂volume, ∀ v w : List ι, v.length=k → w.length=k →
      x∈Q.wordCell v → x∈Q.wordCell w → v=w := by
  induction k with
  | zero => exact Filter.Eventually.of_forall fun x v w hv hw _ _ => by simp [List.length_eq_zero_iff.mp hv,List.length_eq_zero_iff.mp hw]
  | succ k IH =>
    have h := Filter.eventually_all.mpr (fun a => proj_preimage_ae (Q.mat a) IH)
    filter_upwards [Q.unique,h] with x hx hmove v w hv hw hvx hwx
    cases v with
    | nil => simp at hv
    | cons a v =>
      cases w with
      | nil => simp at hw
      | cons b w =>
        obtain rfl := hx a b hvx.1 hwx.1
        have h := hmove a (Q.positive _ _ hvx.1).ne' v w
          (Nat.succ.inj hv) (Nat.succ.inj hw) hvx.2 hwx.2
        rw [h]

def folded (k : ℕ) : PolySize.System (Fin k → ι) where
  box := Q.box
  compact := Q.compact
  convex := Q.convex
  cell := fun w => Q.wordCell (List.ofFn w)
  inside := fun w => Q.wordCell_sub _
  closed := fun w => Q.wordCell_closed _
  polygon := fun w => Q.wordCell_convex _
  unique := by
    filter_upwards [Q.wordCell_ae_unique k] with x hx v w hv hw
    have h := hx (List.ofFn v) (List.ofFn w) List.length_ofFn List.length_ofFn hv hw
    exact List.ofFn_injective h
  F := fun w => projMap (Q.wordMat (List.ofFn w)).toContinuousLinearMap
  G := fun w => projMap (Q.wordMat (List.ofFn w)).symm.toContinuousLinearMap
  D := fun w => fderiv ℝ (projMap (Q.wordMat (List.ofFn w)).symm.toContinuousLinearMap)
  J := fun w y => |(fderiv ℝ (projMap (Q.wordMat (List.ofFn w)).symm.toContinuousLinearMap) y).det|
  into := fun w => Q.wordMat_into _
  smooth := fun w x hx =>
    (proj_analytic _ (Q.wordMat_pos _ _ hx).ne').continuousAt.continuousWithinAt
  image := fun w A hA hconv => proj_convex _ hconv (fun x hx => Q.wordMat_pos _ _ (hA hx))
  undo := fun w x hx => proj_inverse _ (Q.wordMat_pos _ _ hx).ne'
  deriv := by
    intro w y hy
    obtain ⟨x,hx,heq⟩ := hy
    rw [←heq]
    exact (proj_inverse_analytic _ (Q.wordMat_pos _ _ hx).ne').differentiableAt.hasFDerivAt
  jac := fun _ _ _ => rfl
  jcont := fun w => proj_inverse_jac_cont _ (fun x hx => Q.wordMat_pos _ _ hx)

#print axioms WeakBlocks.wordMat_into
#print axioms WeakBlocks.wordCell_ae_unique
#print axioms WeakBlocks.folded

end WeakBlocks


end MAIS.CoinLine.ParityChart
