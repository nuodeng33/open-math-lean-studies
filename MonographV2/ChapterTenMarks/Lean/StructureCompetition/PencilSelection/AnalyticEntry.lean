module

public import StructureCompetition.PencilSelection.AnalyticCrossing

/-!
# Analyticity of the square coordinates

PENCIL-SELECTION.md §3. Analyticity is expressed as real C^ω
regularity. The square coordinates have their original scales.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a : Z}

structure EntryAnalytic (E : Z → Entry) (a : Z) : Prop where
  p : ContDiffAt ℝ ω (fun z => (E z).p) a
  b : ContDiffAt ℝ ω (fun z => (E z).b) a
  z : ContDiffAt ℝ ω (fun x => (E x).z) a
  w : ContDiffAt ℝ ω (fun z => (E z).w) a

variable {E F : Z → Entry} {s : Z → ℝ}

theorem EntryAnalytic.const (A : Entry) : EntryAnalytic (fun _ => A) a :=
  ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const⟩

theorem EntryAnalytic.offset (h : EntryAnalytic E a) (g : EntryAnalytic F a)
    (hs : ContDiffAt ℝ ω s a) : EntryAnalytic (fun z => (E z).offset (F z) (s z)) a :=
  ⟨h.p.add (hs.mul g.p),h.b.add (hs.smul g.b),h.z.add (hs.smul g.z),h.w.add (hs.mul g.w)⟩

theorem EntryAnalytic.scale (h : EntryAnalytic E a) (hs : ContDiffAt ℝ ω s a) :
    EntryAnalytic (fun z => (E z).scale (s z)) a :=
  ⟨hs.mul h.p,hs.smul h.b,hs.smul h.z,hs.mul h.w⟩

theorem analytic_wedge {x y : Z → Pair}
    (hx : ContDiffAt ℝ ω x a) (hy : ContDiffAt ℝ ω y a) :
    ContDiffAt ℝ ω (fun z => wedge (x z) (y z)) a := by
  unfold wedge
  fun_prop

theorem analytic_crossTerm {x : Z → Pair} (hx : ContDiffAt ℝ ω x a) :
    ContDiffAt ℝ ω (fun z => crossTerm (x z)) a := hx.fst.mul hx.snd

theorem analytic_coefs {x y w : Z → Pair}
    (hx : ContDiffAt ℝ ω x a) (hy : ContDiffAt ℝ ω y a) (hw : ContDiffAt ℝ ω w a)
    (hne : wedge (x a) (y a) ≠ 0) :
    ContDiffAt ℝ ω (fun z => cLeft (x z) (y z) (w z)) a ∧
    ContDiffAt ℝ ω (fun z => cRight (x z) (y z) (w z)) a :=
  ⟨(analytic_wedge hw hy).div (analytic_wedge hx hy) hne,
    (analytic_wedge hx hw).div (analytic_wedge hx hy) hne⟩

theorem analytic_combine (A B C : Entry) (hs : ContDiffAt ℝ ω s a) :
    EntryAnalytic (fun z => combineRows A B C (s z)) a := by
  constructor <;> simp only [combineRows] <;> fun_prop

variable (D : Chart) (P : Prefix)

theorem analytic_fiber (hs : ContDiffAt ℝ ω s a) :
    EntryAnalytic (fun z => D.fiber P (s z)) a := analytic_combine _ _ _ hs

theorem analytic_rev (hs : ContDiffAt ℝ ω s a) :
    EntryAnalytic (fun z => D.rev P (s z)) a := analytic_combine _ _ _ hs

theorem analytic_tail (hs : ContDiffAt ℝ ω s a) :
    EntryAnalytic (fun z => D.tail (s z)) a :=
  (EntryAnalytic.const _).offset (EntryAnalytic.const _) hs

theorem analytic_edge (hs : ContDiffAt ℝ ω s a) (hp : (D.rev P (s a)).p ≠ 0) :
    ContDiffAt ℝ ω (fun z => D.edgeLine P (s z)) a ∧
    ContDiffAt ℝ ω (fun z => D.edgeHeight P (s z)) a := by
  have ht := analytic_tail D hs
  have hg : ContDiffAt ℝ ω (fun z => D.edgeGap P (s z)) a :=
    ((((((contDiffAt_const.mul ht.b.snd).add (contDiffAt_const.mul ht.b.fst)).add
      (hs.mul (analytic_crossTerm ht.b))).sub (contDiffAt_const.mul ht.p)).div
      (analytic_rev D P hs).p hp).sub ht.w)
  have hr : ContDiffAt ℝ ω (fun _ : Z => D.r) a := contDiffAt_const
  have hd : ContDiffAt ℝ ω (fun _ : Z => P.displacement) a := contDiffAt_const
  exact ⟨((hr.smul ht.b).sub ht.z).sub (hg.smul hd),
    hg.sub (contDiffAt_const.mul ht.p)⟩

end
end StructureCompetition.PencilSelection
