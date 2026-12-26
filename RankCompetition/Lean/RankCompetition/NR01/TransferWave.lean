module

public import RankCompetition.NR01.TransferPrimitive

/-! Integrate a constant source over a finite collection of disjoint
intervals. The weighted first derivatives and two of the second derivatives
are retained explicitly for the boundary limits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped ContDiff

namespace RankCompetition.NR01.Transfer

structure Wave where
  F : Field
  U : Field
  V : Field
  X : Field
  Y : Field

/-- The entries stand for `F`, `Dx F`, `Dt F - F`, `Dx U`, `Dt U - U`. -/
structure Wave.Solves (w : Wave) (z : Pt) : Prop where
  pos : 0 < w.F z
  sf : Smooth w.F z
  su : Smooth w.U z
  sv : Smooth w.V z
  jf : Jet w.F z (w.U z) (w.V z + w.F z)
  ju : Jet w.U z (w.X z) (w.Y z + w.U z)
  jv : Jet w.V z (w.Y z - w.U z) (w.V z + w.F z - w.X z)
  moments : Moments (w.F z) (w.U z) (w.V z) (w.X z) (w.Y z)

variable {z : Pt}

def shift (x : ℝ) (z : Pt) := (z.1-x)/z.2

lemma smooth_shift (x : ℝ) (ht : 0 < z.2) : Smooth (shift x) z := by
  exact (contDiffAt_fst.sub contDiffAt_const).div contDiffAt_snd ht.ne'

lemma shift_jet (x : ℝ) (ht : 0 < z.2) :
    Jet (shift x) z 1 (-(shift x z)) := by
  apply (((Jet.first z).sub (Jet.const z x)).div (Jet.second z) ht.ne').adjust
  · field_simp
    ring
  · unfold shift
    field_simp
    ring

lemma arc_smooth (f : Field) (h : Smooth f z) :
    Smooth (fun y => arc (f y)) z ∧ Smooth (fun y => arcA (f y)) z ∧
      Smooth (fun y => arcV (f y)) z := by
  have ha : 0 < 1 + (f z)^2 := by positivity
  have hk : Smooth (fun y => 1 + (f y)^2) z :=
    contDiffAt_const.add (ContDiffAt.pow h _)
  have hs : Smooth (fun y => √(1+(f y)^2)) z :=
    ContDiffAt.sqrt hk ha.ne'
  have hw : Smooth (fun y => arc (f y)) z :=
    ContDiffAt.div h (contDiffAt_const.mul hs) (by dsimp; positivity)
  have hv : Smooth (fun y => arcA (f y)) z :=
    contDiffAt_const.div ((contDiffAt_const.mul hk).mul hs) (by dsimp; positivity)
  exact ⟨hw, hv, ((ContDiffAt.neg h).mul hv).sub hw⟩

def endpoint (x : ℝ) : Wave :=
  ⟨arc ∘ shift x, arcA ∘ shift x, arcV ∘ shift x, arcB ∘ shift x, arcY ∘ shift x⟩

lemma endpoint_jf (x : ℝ) (ht : 0 < z.2) :
    Jet (endpoint x).F z ((endpoint x).U z) ((endpoint x).V z + (endpoint x).F z) := by
  apply ((shift_jet x ht).comp (arc_d _)).adjust <;>
    simp only [endpoint, Function.comp_apply, arcV] <;> ring

lemma endpoint_ju (x : ℝ) (ht : 0 < z.2) :
    Jet (endpoint x).U z ((endpoint x).X z) ((endpoint x).Y z + (endpoint x).U z) := by
  apply ((shift_jet x ht).comp (arcA_d _)).adjust <;>
    simp only [endpoint, Function.comp_apply, arcY] <;> ring

lemma endpoint_jv (x : ℝ) (ht : 0 < z.2) :
    Jet (endpoint x).V z ((endpoint x).Y z - (endpoint x).U z)
      ((endpoint x).V z + (endpoint x).F z - (endpoint x).X z) := by
  apply ((shift_jet x ht).comp (arcV_d _)).adjust
  · simp only [endpoint, Function.comp_apply, arcY]
    ring
  · simp only [endpoint, Function.comp_apply, arcV, arcA, arcB]
    field_simp
    ring

def left (x : ℝ) := x - 1/2
def right (x : ℝ) := x + 1/2

lemma left_lt_right (x : ℝ) : left x < right x := by unfold left right; linarith

def span (x : ℝ) (f : Wave → Field) (z : Pt) :=
  f (endpoint (left x)) z - f (endpoint (right x)) z

def beam (x : ℝ) : Wave :=
  ⟨span x Wave.F, span x Wave.U, span x Wave.V, span x Wave.X, span x Wave.Y⟩

lemma beam_solves (x : ℝ) (ht : 0 < z.2) : (beam x).Solves z := by
  have hs : shift (right x) z < shift (left x) z :=
    div_lt_div_of_pos_right (sub_lt_sub_left (left_lt_right x) _) ht
  obtain ⟨a,b,c⟩ := arc_smooth _ (smooth_shift (left x) ht)
  obtain ⟨d,e,f⟩ := arc_smooth _ (smooth_shift (right x) ht)
  refine ⟨sub_pos.mpr (arc_strict hs), ContDiffAt.sub a d, ContDiffAt.sub b e,
    ContDiffAt.sub c f, ?_, ?_, ?_, arc_moments hs.le⟩
  · apply ((endpoint_jf (left x) ht).sub (endpoint_jf (right x) ht)).adjust
    · rfl
    simp only [beam, span]
    ring
  · apply ((endpoint_ju (left x) ht).sub (endpoint_ju (right x) ht)).adjust
    · rfl
    simp only [beam, span]
    ring
  · apply ((endpoint_jv (left x) ht).sub (endpoint_jv (right x) ht)).adjust <;>
      simp only [beam, span] <;> ring

/-- A profile of positive unit intervals, indexed by a finite set. -/
structure Profile (n : ℕ) where
  idx : Finset (Fin n)
  center : Fin n → ℝ
  ht : Fin n → ℝ
  nonempty : idx.Nonempty
  positive : ∀ i ∈ idx, 0 < ht i
  separate : ∀ i ∈ idx, ∀ j ∈ idx, i ≠ j → 1 ≤ |center i - center j|

variable {n : ℕ}

namespace Profile

def mix (a : Profile n) (f : Wave → Field) (z : Pt) :=
  ∑ i ∈ a.idx, a.ht i * f (beam (a.center i)) z

def wave (a : Profile n) : Wave :=
  ⟨a.mix Wave.F, a.mix Wave.U, a.mix Wave.V, a.mix Wave.X, a.mix Wave.Y⟩

lemma solves (a : Profile n) (ht : 0 < z.2) : a.wave.Solves z := by
  let w := fun i => beam (a.center i)
  have s (i) : (w i).Solves z := beam_solves _ ht
  have reg (f : Wave → Field) (h : ∀ i, Smooth (f (w i)) z) : Smooth (a.mix f) z :=
    ContDiffAt.sum (fun i _ => contDiffAt_const.mul (h i))
  refine ⟨Finset.sum_pos (fun i hi => mul_pos (a.positive i hi) (s i).pos) a.nonempty,
    reg _ (fun i => (s i).sf), reg _ (fun i => (s i).su), reg _ (fun i => (s i).sv),
    ?_, ?_, ?_, ?_⟩
  · apply (Jet.sum a.idx (fun i _ => (s i).jf.scale (a.ht i))).adjust
    · rfl
    simp only [mul_add, sum_add_distrib]
    rfl
  · apply (Jet.sum a.idx (fun i _ => (s i).ju.scale (a.ht i))).adjust
    · rfl
    simp only [mul_add, sum_add_distrib]
    rfl
  · apply (Jet.sum a.idx (fun i _ => (s i).jv.scale (a.ht i))).adjust <;>
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] <;> rfl
  · exact Moments.sum a.idx (fun i hi => (s i).moments.scale (a.positive i hi).le)

end Profile

end RankCompetition.NR01.Transfer
