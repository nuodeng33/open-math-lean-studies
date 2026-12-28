module

public import StructureCompetition.PencilSelection.SampleEnclosure

/-!
# One enclosure proof for each of the hundred entries

ONE-DIRECTION-SHARED.md §3. The proposed inverse is a fixed dyadic
matrix. Every entry of the product differs from the identity by less
than one twentieth throughout the prescribed box.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev TenWeights := ℕ → ℕ → CheckedScalar

def asTen (w : TenWeights) : TenMatrix :=
  Matrix.of fun i j => (w i.val j.val).val

def testTable (z : InBox) :=
  readingMatrix (centerReadings (seedPrefix z.val)) (headReadings z.val) (lowReadings z.val)

def sampledDot (w : TenWeights) (z : InBox) (i j : ℕ) :=
  checkedSum (fun k => w i k*checkSample z k j) 10

def nearIdentity (x : CheckedScalar) (i j : ℕ) :=
  let y := x - if i=j then checkedOne else checkedZero
  (checkedOne/20-y).positive && (checkedOne/20+y).positive

def allDots (w : TenWeights) :=
  checkCount (fun i => checkCount (fun j => nearIdentity (sampledDot w midSeed i j) i j) 10) 10

theorem sampledDot_val (w : TenWeights) (z : InBox) (i j : Fin 10) :
    (sampledDot w z i.val j.val).val = (asTen w * testTable z) i j := by
  rw [sampledDot,checkedSum_val,← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [scalar_mul,checkSample_val]
  rfl

theorem nearIdentity_bound {x : CheckedScalar} {i j : Fin 10}
    (h : nearIdentity x i.val j.val = true) :
    |x.val-(if i=j then (1:ℝ) else 0)| < 1/20 := by
  obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
  let c := if i.val=j.val then checkedOne else checkedZero
  have hi : 0 < 1/20-(x.val-c.val) := CheckedScalar.pos hh
  have hj : 0 < 1/20+(x.val-c.val) := CheckedScalar.pos ht
  have he : (if i=j then (1:ℝ) else 0) = c.val := by
    by_cases eq : i=j
    · subst i;rw [ite_eq_left rfl];unfold c;rw [ite_eq_left rfl];rfl
    rw [ite_eq_right eq]
    unfold c
    rw [ite_eq_right (show i.val ≠ j.val from fun h => eq (Fin.ext h))]
    rfl
  rw [he,abs_lt]
  constructor <;> linarith

theorem sameSample (z : InBox) (i j : ℕ) :
    SameBox (checkSample z i j) (checkSample midSeed i j) := by
  unfold SameBox checkSample
  dsimp only
  split <;> rfl

theorem SameBox.near {x y : CheckedScalar} (h : SameBox x y) (i j : ℕ) :
    nearIdentity x i j = nearIdentity y i j := by
  let c := if i=j then checkedOne else checkedZero
  have hc : SameBox c c := Eq.refl _
  have hv : SameBox (checkedOne/20) (checkedOne/20) := Eq.refl _
  exact congrArg₂ Bool.and (congrArg Enclosure.above (hv.sub (h.sub hc)))
    (congrArg Enclosure.above (hv.add (h.sub hc)))

theorem testTable_invertible {w : TenWeights} (h : allDots w = true) (z : InBox) :
    (testTable z).det ≠ 0 := by
  apply ten_invertible (B := asTen w)
  intro i j
  rw [← sampledDot_val]
  apply nearIdentity_bound
  have hs : SameBox (sampledDot w z i.val j.val) (sampledDot w midSeed i.val j.val) :=
    sameBox_sum (fun k => SameBox.mul (show SameBox (w i.val k) (w i.val k) from Eq.refl _)
      (sameSample z k j.val)) 10
  rw [hs.near]
  exact (checkCount_spec _ _).mp ((checkCount_spec _ _).mp h _ i.isLt) _ j.isLt

end
end StructureCompetition.PencilSelection
