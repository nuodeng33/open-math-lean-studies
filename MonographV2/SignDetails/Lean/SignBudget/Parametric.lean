module

public import SignBudget.Statement

@[expose] public section

/-!
# A polynomial equation for the moment infimum, before specializing the gap

Keep the interval width h as a coefficient variable throughout the reduction.
The global leading coefficient in the penalty parameter can specialize to zero.
The equation still holds at those exceptional h.
-/

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil.Family

open MvPolynomial Filter Topology
variable {r : ℕ}

abbrev Input (r : ℕ) := MvPolynomial (Fin r) ℝ[X]

def fiber (F : Input r) (h : ℝ) : Form r :=
  map (Polynomial.evalRingHom h) F

def size (F : Input r) :=
  2 * (Finset.univ.sup fun i : Fin r => (pderiv i F).totalDegree) + 1

theorem odd (F : Input r) : Odd (size F) := ⟨_, rfl⟩

def rules (F : Input r) : Rules (size F) r where
  support i := insert 0 (pderiv i F).support
  small i a ha := by
    rcases Finset.mem_insert.mp ha with rfl|h
    · rw [map_zero]
      unfold size
      omega
    · have hd : a.degree ≤ (pderiv i F).totalDegree := MvPolynomial.le_totalDegree h
      have ht := hd.trans (Finset.le_sup
        (f := fun i => (pderiv i F).totalDegree) (Finset.mem_univ i))
      unfold size
      omega

def mult (F : Input r) (i : Fin r) (a : Word r) : ℝ[X][X] :=
  Polynomial.C (if a = 0 then 1 else 0) - Polynomial.X *
    Polynomial.C (Polynomial.C (leading (size F) i)⁻¹ * (pderiv i F).coeff a)

def lift (F : Input r) : Square (size F) r ℝ[X][X] :=
  ∑ a ∈ (penalty (size F) r).support ∪ F.support,
    (Polynomial.C (Polynomial.C ((penalty (size F) r).coeff a)) +
      Polynomial.X * Polynomial.C (F.coeff a)) •
      (rules F).action (mult F) a

def spec (h s : ℝ) : ℝ[X][X] →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom h) s

@[simp] theorem spec_C (h s : ℝ) (x : ℝ[X]) : spec h s (Polynomial.C x) = x.eval h := by
  simp [spec]

@[simp] theorem spec_X (h s : ℝ) : spec h s Polynomial.X = s := by simp [spec]

theorem spec_mult (F : Input r) (h s : ℝ) (i : Fin r) (a : Word r) :
    spec h s (mult F i a) = (rhs (size F) (fiber F h) s i).coeff a := by
  simp only [mult, map_sub, map_mul, spec_C, spec_X,
    Polynomial.eval_C, rhs, fiber, pderiv_map, AddMonoidAlgebra.coeff_sub,
    sub_apply, coeff_one, coeff_C_mul, coeff_map, Polynomial.coe_evalRingHom]
  split <;> simp <;> ring

def val (F : Input r) (h s : ℝ) (i : Fin r) (a : Word r) :=
  (rhs (size F) (fiber F h) s i).coeff a

theorem eval_lift (F : Input r) (h s : ℝ) :
    (lift F).map (spec h s) =
      (rules F).polyAction (val F h s) (RingHom.id ℝ) (objective (size F) (fiber F h) s) := by
  let U := (penalty (size F) r).support ∪ F.support
  let D := objective (size F) (fiber F h) s
  have hh : D.support ⊆ U := by
    intro a ha
    contrapose ha
    simp only [U,Finset.mem_union,not_or,notMem_support_iff] at ha
    rw [notMem_support_iff]
    simp [D,objective,coeff_C_mul,ha.1, fiber, coeff_map, ha.2]
  have hm (a : Word r) :
      ((rules F).action (mult F) a).map (spec h s) =
        (rules F).action (val F h s) a := by
    rw [Rules.action_map]
    simp only [spec_mult]
    rfl
  rw [Rules.polyAction, Finset.sum_subset hh (by
    intro a _ h
    change (RingHom.id ℝ) (D.coeff a) • _ = _
    rw [notMem_support_iff.mp h,map_zero,zero_smul])]
  ext i j
  simp only [lift,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,
    map_add,map_mul,spec_C,spec_X,Polynomial.eval_C, RingHom.id_apply, objective,
    AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, fiber, coeff_map,
    Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hm]
  rfl

theorem char_eq {F : Input r} {h s : ℝ} {z : Fin r → ℝ}
    (hz : stationary (size F) (fiber F h) s z) :
    ((lift F).map (spec h s)).charpoly.eval
      (eval z (objective (size F) (fiber F h) s)) = 0 := by
  rw [eval_lift]
  apply Rules.char_root_of_solution
  intro i
  rw [hz i, Finset.sum_coe_sort (rules F |>.support i)
    (fun a => val F h s i a * monomialValue z a), eval_eq']
  apply Finset.sum_subset
  · intro a ha
    contrapose ha
    rw [notMem_support_iff]
    change a ∉ insert 0 (pderiv i F).support at ha
    simp only [Finset.mem_insert,not_or] at ha
    simp [rhs, fiber,pderiv_map,coeff_C_mul,coeff_one,ha.1,coeff_map,
      notMem_support_iff.mp ha.2]
  · intro a _ ha
    rw [notMem_support_iff.mp ha,zero_mul]


open Polynomial
section Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ[X][X])

def row (j : ℕ) : ℝ[X][X] := M.charpoly.coeff j * Polynomial.X ^ j
def height : ℕ := (Finset.range (Fintype.card ι+1)).sup fun j => (row M j).natDegree
def entry (j : ℕ) : ℝ[X] := (row M j).coeff (height M)

theorem entry_nonzero (h : 0 < Fintype.card ι) :
    ∃ j ≤ Fintype.card ι, entry M j ≠ 0 := by
  let n := Fintype.card ι
  have hn : n ∈ Finset.range (n+1) := Finset.mem_range_succ_iff.mpr le_rfl
  have he : row M n = (Polynomial.X : ℝ[X][X]) ^ n := by
    have hd := M.charpoly_monic.coeff_natDegree
    rw [M.charpoly_natDegree_eq_dim] at hd
    rw [row,hd,one_mul]
  have hl : n ≤ height M := by
    simpa only [he, natDegree_X_pow,height] using
      (Finset.le_sup (f := fun j => (row M j).natDegree) hn)
  obtain ⟨j,hj,hh⟩ := Finset.exists_mem_eq_sup _ ⟨_,hn⟩ (fun i => (row M i).natDegree)
  change height M = (row M j).natDegree at hh
  have hu : row M j ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hh
    exact (h.trans_le hl).ne hh.symm
  refine ⟨j,Finset.mem_range_succ_iff.mp hj,?_⟩
  rw [entry,hh,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hu

theorem specialize_row (h : ℝ) (j : ℕ) :
    crestRow (M.map (mapRingHom (evalRingHom h))) j =
      (row M j).map (evalRingHom h) := by
  rw [crestRow,Matrix.charpoly_map,Polynomial.coeff_map,row,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X]
  rfl

theorem limit_equation (h : ℝ) {f : ℝ → ℝ} {u : ℝ}
    (hf : Tendsto f atTop (𝓝 u))
    (he : ∀ s > (0:ℝ), ((M.map (spec h s)).charpoly).eval (s * f s) = 0) :
    (∑ j ∈ Finset.range (Fintype.card ι+1), (entry M j).eval h * u^j) = 0 := by
  have ht : Tendsto (fun s : ℝ =>
      ((M.map (spec h s)).charpoly).eval (s * f s) / s ^ height M) atTop
      (𝓝 (∑ j ∈ Finset.range (Fintype.card ι+1), (entry M j).eval h * u^j)) := by
    have hp (s : ℝ) : M.map (spec h s) =
        (M.map (mapRingHom (evalRingHom h))).map (Polynomial.eval s) := by
      ext
      simp [spec,Polynomial.eval_map]
    simp only [hp, eval_charpoly_scaled, Finset.sum_div, mul_div_right_comm, specialize_row]
    apply tendsto_finsetSum
    intro j hj
    have hd : ((row M j).map (evalRingHom h)).natDegree ≤ height M :=
      natDegree_map_le.trans (Finset.le_sup (f := fun j => (row M j).natDegree) hj)
    simpa only [entry,Polynomial.coeff_map,Polynomial.coe_evalRingHom] using
      (tendsto_eval_div_crest_power _ hd).mul (hf.pow j)
  apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [he s hs, zero_div]

end Matrix

def coeffs (F : Input r) := entry (lift F)
def length (F : Input r) := Fintype.card (Grid (size F) r)

theorem length_pos (F : Input r) : 0 < length F := by
  unfold length
  rw [card_grid]
  exact pow_pos (show 0 < size F from by unfold size; omega) _

theorem coeffs_nonzero (F : Input r) : ∃ j ≤ length F, coeffs F j ≠ 0 :=
  entry_nonzero (lift F) (length_pos F)

theorem equation (F : Input r) (h : ℝ)
    (hF : ∀ z, 0 ≤ MvPolynomial.eval z (fiber F h)) :
    (∑ j ∈ Finset.range (length F+1), (coeffs F j).eval h * (infVal (fiber F h))^j) = 0 := by
  apply limit_equation (lift F) h (tendsto_minObjective_div (odd F) hF)
  intro s hs
  obtain ⟨z,hz,he⟩ := exists_stationary_value (odd F) hF hs
  simpa only [mul_div_cancel₀ _ hs.ne',he] using char_eq hz

def shift : ℚ[X] →+* ℝ[X] := Polynomial.eval₂RingHom
  (Polynomial.C.comp (Rat.castHom ℝ)) (1-Polynomial.X)

def momentFamily (m p : ℕ) : Input (width m) := MvPolynomial.map shift (rationalScore m p)

theorem momentFamily_fiber (m p : ℕ) (h : ℝ) :
    fiber (momentFamily m p) h = score m p (1-h) := by
  have he : (evalRingHom h).comp shift = Center.atGap (1-h) := by
    ext <;> simp [shift,Center.atGap]
  rw [fiber,momentFamily,MvPolynomial.map_map,he,rationalScore_eq]

theorem score_equation (m p : ℕ) (h : ℝ) :
    let F := momentFamily m p
    (∑ j ∈ Finset.range (length F+1),
      (coeffs F j).eval h * (infVal (score m p (1-h)))^j) = 0 := by
  rw [←momentFamily_fiber]
  exact equation _ _ (by rw [momentFamily_fiber]; exact score_nonneg _ _ _)

end SignBudget.Pencil.Family
