module

public import StructureCompetition.PencilSelection.Eliminant

/-!
# The ten observed rows

The unobserved eleventh row is X³. The exact product structure of
the two-gate space implies that the quartic square has no component
in the eight higher rows, even before passing to the limit.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

inductive Label
  | rowM | rowA | rowB | rowC | rowD | rowP | rowI | rowJ | rowX | rowY
  deriving DecidableEq, Fintype

abbrev Reader := Label → PolyRow

def bit (i j : Label) : ℝ := if i = j then 1 else 0

def units (i : Label) : List ℝ :=
  [bit i .rowB,bit i .rowM,bit i .rowA,bit i .rowC,bit i .rowD,bit i .rowP,bit i .rowI,bit i .rowJ,
    bit i .rowX,bit i .rowY,0]

def trace (r : Reader) (f : ℝ[X]) : Trace ℝ :=
  ⟨r .rowM f,r .rowA f,r .rowB f,r .rowC f,r .rowD f,r .rowP f,r .rowI f,r .rowJ f,r .rowX f,r .rowY f⟩

def gauge (D : Data) (r : Reader) : Gauge ℝ :=
  let ω := D.h*D.q
  let z := D.q*D.q
  ⟨r .rowP ω,r .rowI ω,r .rowJ ω,r .rowX ω,r .rowY ω,r .rowX z,r .rowY z⟩

structure Reads (D : Data) (r : Reader) : Prop where
  values : ∀ i : Label, D.full.reads (r i) (units i)
  tiny : D.tiny.space = D.e*D.e
  middle : D.middle.space = D.u*D.u

structure Along (B : ℕ → Data) (r : ℕ → Reader) (l : Reader) : Prop where
  near : Near B
  moving : ∀ᶠ n in atTop, Reads (B n) (r n)
  limit : Reads origin l
  row : ∀ i : Label, RowLimit (fun n => r n i) (l i)

variable {B : ℕ → Data} {D : Data} {r : Reader}

theorem Near.readers (h : Near B) : ∃ r l, Along B r l := by
  choose s j hv hw ht using fun i => h.fullFit.fit (units i) rfl
  have he : ∀ᶠ n in atTop, ∀ i, (B n).full.reads (s i n) (units i) :=
    eventually_all.mpr hv
  refine ⟨fun n i => s i n,j,h,?_,⟨hw,?_,?_⟩,ht⟩
  · filter_upwards [he,h.tiny_eq,h.middle_eq] with n hu hf hg
    exact ⟨hu,hf,hg⟩
  · exact h.tinyFit.track.size.eq (drift_square_size _) origin_valid.tiny_le
  exact h.middleFit.track.size.eq origin_valid.u_size origin_valid.middle_le

theorem Reads.old (h : Reads D r) (i : Label) {f : ℝ[X]} (hf : f ∈ D.v) :
    r i f = 0 := (h.values i).1 f hf

theorem Reads.cols (h : Reads D r) (i : Label) :
    r i (D.t*D.q) = bit i .rowB ∧ r i (D.t*D.t) = bit i .rowM ∧
    r i (D.t*D.h) = bit i .rowA ∧ r i (D.t*X^2) = bit i .rowC ∧
    r i (D.t*X) = bit i .rowD ∧ r i (D.h*D.h) = bit i .rowP ∧
    r i (D.h*X^2) = bit i .rowI ∧ r i (D.h*X) = bit i .rowJ ∧
    r i (D.q*X^2) = bit i .rowX ∧ r i (D.q*X) = bit i .rowY ∧
    r i (X^3) = 0 := by
  simpa only [Data.full,Data.partial,Data.middle,Table.push,units,List.map_cons,
    List.map_nil,List.cons.injEq,and_true] using (h.values i).2

theorem Reads.early_zero (h : Reads D r) (i : Label) {f : ℝ[X]} (hf : f ∈ D.e*D.e)
    (hx : i ≠ .rowX) (hy : i ≠ .rowY) : r i f = 0 := by
  rw [← h.tiny] at hf
  change f ∈ augment (augment (augment D.u (X^3)) (D.q*X)) (D.q*X^2) at hf
  obtain ⟨a,ha,c,rfl⟩ := mem_augment.mp hf
  obtain ⟨b,hb,d,rfl⟩ := mem_augment.mp ha
  obtain ⟨z,hz,e,rfl⟩ := mem_augment.mp hb
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃⟩ := h.cols i
  simp [map_add,map_smul,h₁,h₂,h₃,h.old i (u_v D hz),bit,hx,hy]

theorem Reads.middle_zero (h : Reads D r) (i : Label) {f : ℝ[X]} (hf : f ∈ D.u*D.u)
    (hp : i ≠ .rowP) (hi : i ≠ .rowI) (hj : i ≠ .rowJ) (hx : i ≠ .rowX) (hy : i ≠ .rowY) :
    r i f = 0 := by
  rw [← h.middle] at hf
  change f ∈ augment (augment (augment (D.lowBlock D.v).space
    (D.h*X)) (D.h*X^2)) (D.h*D.h) at hf
  obtain ⟨a,ha,c,rfl⟩ := mem_augment.mp hf
  obtain ⟨b,hb,d,rfl⟩ := mem_augment.mp ha
  obtain ⟨z,hz,e,rfl⟩ := mem_augment.mp hb
  obtain ⟨z₁,hz₁,c₁,rfl⟩ := mem_augment.mp hz
  obtain ⟨z₂,hz₂,c₂,rfl⟩ := mem_augment.mp hz₁
  obtain ⟨z₃,hz₃,c₃,rfl⟩ := mem_augment.mp hz₂
  obtain ⟨_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.cols i
  simp [map_add,map_smul,h₁,h₂,h₃,h₄,h₅,h₆,h.old i hz₃,bit,hp,hi,hj,hx,hy]

theorem Reads.quartic_square (h : Reads D r) (i : Label) :
    r i (D.q*D.q) = bit i .rowX * (gauge D r).k₁ + bit i .rowY * (gauge D r).k₂ := by
  have he := mul_mem_mul (D_Q D) (D_Q D)
  by_cases hx : i = .rowX
  · subst i; simp [bit,gauge]
  by_cases hy : i = .rowY
  · subst i; simp [bit,gauge]
  rw [h.early_zero i he hx hy]
  simp [bit,hx,hy]

theorem Reads.cross (h : Reads D r) (i : Label) :
    r i (D.h*D.q) = bit i .rowP * (gauge D r).w₀ + bit i .rowI * (gauge D r).w₁ +
      bit i .rowJ * (gauge D r).w₂ + bit i .rowX * (gauge D r).w₃ + bit i .rowY * (gauge D r).w₄ := by
  have he := mul_mem_mul (D_H D) (e_u D (D_Q D))
  cases i <;> first | solve | simp [bit,gauge]
                     | rw [h.middle_zero _ he (by decide) (by decide) (by decide)
                         (by decide) (by decide)]; simp [bit]

end
end StructureCompetition.PencilSelection
