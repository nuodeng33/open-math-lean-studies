module

public import StructureCompetition.IsolatedGaps.AllGates

/-! Local continuity of normalization in ordinary Euclidean coefficient coordinates. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection SemiGeometry Topology Filter
open scoped Polynomial
noncomputable section

lemma coefficient_cont {n : ℕ} (i : ℕ) :
    Continuous (fun x : VectorAt n => (make x).coeff i) :=
  poly_continuous (make_rows i)

lemma translates_poly (n : ℕ) :
    Rows (fun x : VectorAt n × ℝ => taylor x.2 (make x.1)) := by
  simp only [taylor_apply]
  exact comp_rows (make_rows.pull PMap.fst) (make_short.pull Prod.fst)
    ((Rows.fixed X).add (Rows.scalar PMap.snd.scalar))

variable {n : ℕ} {x : VectorAt n}

lemma offset_cont (hn : 0 < n) (ht : (make x).coeff n ≠ 0) :
    ContinuousAt (fun y => offset n (make y)) x := by
  exact (coefficient_cont _).continuousAt.neg.div
    (continuousAt_const.mul (coefficient_cont _).continuousAt)
    (mul_ne_zero (by exact_mod_cast hn.ne') ht)

lemma centered_cont (hn : 0 < n) (ht : (make x).coeff n ≠ 0) (i : ℕ) :
    ContinuousAt (fun y => (centered n (make y)).coeff i) x := by
  simp only [centered,coeff_C_mul]
  have hu : ContinuousAt (fun y => (y,offset n (make y))) x :=
    continuousAt_id.prodMk (offset_cont hn ht)
  have hw := (poly_continuous (translates_poly n i)).continuousAt.comp hu
  simp only [Function.comp_def] at hw
  have ha : ContinuousAt (fun y => ((make y).coeff n)⁻¹) x :=
    (coefficient_cont n).continuousAt.inv₀ ht
  exact ha.mul hw

lemma beta_cont (hn : 0 < n) (ht : (make x).coeff n ≠ 0) :
    ContinuousAt (fun y => betaRow n (make y)) x := centered_cont hn ht _

lemma canonical_cont (hn : 0 < n) (ht : (make x).coeff n ≠ 0) (hb : betaRow n (make x) ≠ 0)
    (i : ℕ) : ContinuousAt (fun y => (canonical n (make y)).coeff i) x := by
  have hs : ContinuousAt (fun y => root3 (betaRow n (make y))) x :=
    root3_continuous.continuousAt.comp (beta_cont hn ht)
  simp only [canonical,dilate,coeff_C_mul,scale_coeff]
  exact ((hs.pow n).inv₀ (pow_ne_zero _ (root3_ne hb))).mul
    ((hs.pow i).mul (centered_cont hn ht _))

lemma decode_cont {T : Type*} [TopologicalSpace T] {a : T} {Y : T → ℝ[X]}
    (l : Level) (hy : ∀ i, ContinuousAt (fun x => (Y x).coeff i) a) :
    ContinuousAt (fun x => decode l (Y x)) a := by
  unfold decode
  refine (hy (l.degree-2)).prodMk (continuousAt_pi.mpr ?_)
  intro i
  simp only [coordinates,tail,coeff_sub]
  have hh : Rows (fun u : ℝ × ℝ => header l u.1 u.2) :=
    Rows.head l PMap.fst.scalar PMap.snd.scalar
  have he := (poly_continuous (hh i)).continuousAt.comp
    ((hy (l.degree-2)).prodMk (hy (l.degree-3)))
  simp only [Function.comp_def] at he
  exact (hy i.val).sub he

def localData (l : Level) (x : VectorAt l.degree) :=
  decode l (canonical l.degree (make x))

theorem localData_cont {l : Level} {y : VectorAt l.degree} (ht : (make y).coeff l.degree ≠ 0)
    (hb : betaRow l.degree (make y) ≠ 0) : ContinuousAt (localData l) y :=
  decode_cont l (canonical_cont (by have := l.degree_pos;omega) ht hb)

end

end StructureCompetition.IsolatedGaps
