import RestoredFoldInverse

namespace StructureCompetition.IsolatedGaps.BasicChart
open Polynomial Filter Topology
open StructureCompetition.PencilSelection (translated_row)
open scoped Polynomial
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {p : E → ℝ[X]} {a : E → ℝ} {n : ℕ}

lemma translated (hd : ∀ᶠ y in 𝓝 x, (p y).natDegree ≤ n)
    (hp : ∀ i, DifferentiableAt ℝ (fun y => (p y).coeff i) x)
    (ha : DifferentiableAt ℝ a x) (i : ℕ) :
    DifferentiableAt ℝ (fun y => (taylor (a y) (p y)).coeff i) x := by
  let f := fun y => ∑ j ∈ Finset.range (n-i+1), ((j+i).choose i : ℝ)*(p y).coeff (j+i)*(a y)^j
  have hf : DifferentiableAt ℝ f x :=
    DifferentiableAt.fun_sum fun j _ =>
      ((differentiableAt_const _).mul (hp _)).mul (ha.pow j)
  exact hf.congr_of_eventuallyEq (hd.mono fun _ h => translated_row h _ _)

lemma cube_root_deriv {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℝ root3 t := by
  have h : HasDerivAt (fun u : ℝ => u ^ 3) (3*(root3 t)^2) (root3 t) := by
    simpa using hasDerivAt_pow 3 (root3 t)
  exact (h.of_local_left_inverse root3_continuous.continuousAt
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (root3_ne ht)))
    (Filter.Eventually.of_forall cube_root3)).differentiableAt

variable {l : Level}

theorem pack_diff (u : RawInput l) (hs : u.2.2.1 ≠ 0) : DifferentiableAt ℝ (packRaw l) u := by
  let p := fun y : RawInput l => dilate l.degree y.2.2.1 (encode l 1 y.2.2.2)
  have hs' : DifferentiableAt ℝ (fun y : RawInput l => y.2.2.1) u := by fun_prop
  have hd : ∀ᶠ y in 𝓝 u, (p y).natDegree ≤ l.degree := by
    filter_upwards [hs'.continuousAt.eventually_ne hs] with y hy
    exact ((dilate_degree _ hy _).trans (encode_head l 1 y.2.2.2).degree).le
  have dp (i : ℕ) : DifferentiableAt ℝ (fun y => (p y).coeff i) u := by
    simp only [p,dilate,coeff_C_mul,scale_coeff]
    have hg : DifferentiableAt ℝ (fun y : RawInput l => y.2.2.2) u := by fun_prop
    have he := (poly_smooth (encode_rows l 1 i)).differentiable one_ne_zero
    exact ((hs'.pow _).inv (pow_ne_zero _ hs)).mul ((hs'.pow i).mul ((he _).comp u hg))
  have hb : DifferentiableAt ℝ (fun y : RawInput l => y.2.1) u := by fun_prop
  refine differentiableAt_pi.mpr ?_
  intro i
  simp only [packRaw,coordinates,restore,coeff_C_mul]
  exact differentiableAt_fst.mul (translated hd dp hb i.val)

variable (y : VectorAt l.degree)
    (ht : (make y).coeff l.degree ≠ 0)

lemma read_diff (i : ℕ) : DifferentiableAt ℝ (fun z => (make z).coeff i) y :=
  (poly_smooth (make_rows _)).differentiable one_ne_zero y

include ht

lemma offset_diff : DifferentiableAt ℝ (fun z => offset l.degree (make z)) y := by
  have hh := l.degree_pos
  have hn : 0 < l.degree := by omega
  have hlt : (l.degree:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ds : DifferentiableAt ℝ (fun z => (l.degree:ℝ)*(make z).coeff l.degree) y :=
    (differentiableAt_const (l.degree:ℝ)).mul (read_diff y l.degree)
  have ds' := ds.inv (mul_ne_zero hlt ht)
  simp only [offset,div_eq_mul_inv]
  exact (read_diff y (l.degree-1)).neg.mul ds'

lemma center_diff (i : ℕ) :
    DifferentiableAt ℝ (fun z => (centered l.degree (make z)).coeff i) y := by
  simp only [centered,coeff_C_mul]
  have hd : ∀ᶠ z : VectorAt l.degree in 𝓝 y, (make z).natDegree ≤ l.degree :=
    .of_forall (fun z => (make_height z).trans (by omega))
  exact ((read_diff y _).inv ht).mul (translated hd (read_diff y) (offset_diff y ht) i)

variable (hb : betaRow l.degree (make y) ≠ 0)
include hb

lemma root_diff :
    DifferentiableAt ℝ (fun z => root3 (betaRow l.degree (make z))) y :=
  (cube_root_deriv hb).comp y (center_diff y ht _)

lemma canonical_diff (i : ℕ) :
    DifferentiableAt ℝ (fun z => (canonical l.degree (make z)).coeff i) y := by
  simp only [canonical,dilate,coeff_C_mul,scale_coeff]
  have h := root_diff y ht hb
  exact ((h.pow _).inv (pow_ne_zero _ (root3_ne hb))).mul ((h.pow i).mul (center_diff y ht _))

lemma local_diff : DifferentiableAt ℝ (localData l) y := by
  have hc := canonical_diff y ht hb
  unfold localData decode
  refine (hc _).prodMk (differentiableAt_pi.mpr ?_)
  intro i
  simp only [coordinates,tail,coeff_sub,header,coeff_add,coeff_C_mul]
  exact (hc _).sub (((differentiableAt_const _).add ((hc _).mul (differentiableAt_const _))).add
    ((hc _).mul (differentiableAt_const _)))

theorem unpack_diff : DifferentiableAt ℝ (unpackRaw l) y :=
  (read_diff y _).prodMk ((offset_diff y ht).neg.prodMk
    (((root_diff y ht hb).inv (root3_ne hb)).prodMk (local_diff y ht hb)))

end
end StructureCompetition.IsolatedGaps.BasicChart
