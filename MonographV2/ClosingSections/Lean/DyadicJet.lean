import DyadicInterval
import SignedTailRounded
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
structure DyadicJet (ι κ : Type*) where
  c : DyadicIvl
  a : ι→DyadicIvl
  H : ι→ι→DyadicIvl
  k : κ→DyadicIvl

def DyadicJet.Sound (D:DyadicJet ι κ) (S:ℤ) (x:TaylorModel ι κ) : Prop :=
  D.c.Holds S x.c ∧ (∀ i,(D.a i).Holds S (x.a i)) ∧
  (∀ i j,(D.H i j).Holds S (x.H i j)) ∧ (∀ k,(D.k k).Holds S (x.k k))
def DyadicJet.normA (D:DyadicJet ι κ):ℤ := ∑ i,(D.a i).absUpper
def DyadicJet.normOther (D:DyadicJet ι κ):ℤ := (∑ i,∑ j,(D.H i j).absUpper)+∑ k,(D.k k).absUpper

theorem DyadicIvl.absUpper_boundScaled {S:ℤ} (hS:0<S) {i:DyadicIvl} {x:ℝ} (hx:i.Holds S x) : (S:ℝ)*|x| ≤ (i.absUpper:ℝ) := by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  rw [←abs_of_pos hs,←abs_mul]
  unfold DyadicIvl.absUpper
  push_cast
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx.1),hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

omit [Fintype κ] in
theorem DyadicJet.normA_sound {D:DyadicJet ι κ} {x:TaylorModel ι κ} {S:ℤ} (hS:0<S) (h:D.Sound S x) : x.linearNorm ≤ (D.normA:ℝ)/S := by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  apply (le_div_iff₀ hs).mpr
  unfold TaylorModel.linearNorm DyadicJet.normA
  rw [mul_comm,Finset.mul_sum]
  push_cast
  exact Finset.sum_le_sum fun i _=>DyadicIvl.absUpper_boundScaled hS (h.2.1 i)

theorem DyadicJet.normOther_sound {D:DyadicJet ι κ} {x:TaylorModel ι κ} {S:ℤ} (hS:0<S) (h:D.Sound S x) : x.otherNorm ≤ (D.normOther:ℝ)/S := by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  apply (le_div_iff₀ hs).mpr
  unfold TaylorModel.otherNorm DyadicJet.normOther
  rw [mul_comm,mul_add]; simp_rw [Finset.mul_sum]
  push_cast
  exact add_le_add (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>DyadicIvl.absUpper_boundScaled hS (h.2.2.1 i j)) (Finset.sum_le_sum fun k _=>DyadicIvl.absUpper_boundScaled hS (h.2.2.2 k))

def DyadicJet.freshBound (S:ℤ) (x y:DyadicJet ι κ):ℤ := ceilDivInt (x.normA*y.normOther+y.normA*x.normOther+x.normOther*y.normOther) S

theorem DyadicJet.freshBound_sound {S:ℤ} (hS:0<S) {X Y:DyadicJet ι κ} {x y:TaylorModel ι κ} (hx:X.Sound S x) (hy:Y.Sound S y) :
    x.linearNorm*y.otherNorm+y.linearNorm*x.otherNorm+x.otherNorm*y.otherNorm ≤ (DyadicJet.freshBound S X Y:ℝ)/S := by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have ax:=DyadicJet.normA_sound hS hx; have ay:=DyadicJet.normA_sound hS hy
  have bx:=DyadicJet.normOther_sound hS hx; have by_:=DyadicJet.normOther_sound hS hy
  have xA:0≤x.linearNorm:=by unfold TaylorModel.linearNorm; positivity
  have yA:0≤y.linearNorm:=by unfold TaylorModel.linearNorm; positivity
  have xB:0≤x.otherNorm:=by unfold TaylorModel.otherNorm; positivity
  have yB:0≤y.otherNorm:=by unfold TaylorModel.otherNorm; positivity
  let n := X.normA*Y.normOther+Y.normA*X.normOther+X.normOther*Y.normOther
  calc
    _ ≤ ((X.normA:ℝ)/S)*((Y.normOther:ℝ)/S)+((Y.normA:ℝ)/S)*((X.normOther:ℝ)/S)+((X.normOther:ℝ)/S)*((Y.normOther:ℝ)/S) := by
      exact add_le_add (add_le_add (mul_le_mul ax by_ yB (xA.trans ax)) (mul_le_mul ay bx xB (yA.trans ay))) (mul_le_mul bx by_ yB (xB.trans bx))
    _ = (n:ℝ)/S/S := by unfold n; push_cast; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hs.le
      exact (div_le_iff₀ hs).mpr (ediv_ceil_bound n S hS)
#print axioms DyadicJet.freshBound_sound
end
end ChapterSixVolume
