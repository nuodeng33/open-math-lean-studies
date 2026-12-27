module

public import FixedXC.SpatialWeakIff
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Row covers by weakly ordered signed four-dimensional charts.
We charge only the selected rows even if different charts overlap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

open PolygonXC

variable {n t d : ℕ} {k : Fin t → ℕ} {J : Type} {M : Fin n → J → ℝ}
    {e : ∀ a, Fin (k a) → Fin n}

/-- A chart may repeat old rows, reorder them, and choose entirely
new signed coordinates. All columns of that chart share one row model. -/
def WeakCharts (M : Fin n → J → ℝ) (t : ℕ) : Prop :=
  ∃ (k : Fin t → ℕ) (e : ∀ a, Fin (k a) → Fin n),
    Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2) ∧
    ∀ a, ∃ Q : Fin (k a) → Row 4, WeakOrder Q ∧
      ∀ j : J, ∃ c, ∀ i, M (e a i) j = eval (Q i) c

private theorem width_blocks (h : Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2))
    {w : Fin t → ℕ} (hw : ∀ a, Width (M ∘ e a) (w a)) : Width M (∑ a, w a) := by
  classical
  obtain ⟨s,hs⟩ := h.hasRightInverse
  choose U hu hv using hw
  let D : Share.Dictionary (Fin n) (Σ a, Fin (w a)) :=
    { row i p := if he : (s i).1 = p.1 then U p.1 (he ▸ (s i).2) p.2 else 0
      nn i p := by
        split
        · exact hu _ _ _
        · exact le_rfl }
  refine D.width (by simp [Fintype.card_sigma]) (fun j => ?_)
  choose c hc he using fun a => hv a j
  refine ⟨fun p => c p.1 p.2,fun p => hc _ _,fun i => ?_⟩
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem (s i).1 (Finset.mem_univ _)]
  · have hh := he (s i).1 (s i).2
    have hi : e (s i).1 (s i).2 = i := hs i
    rw [Function.comp_apply,hi] at hh
    simpa [D] using hh
  · intro a _ ha
    simp [D,Ne.symm ha]

/-- A cover admits a disjoint refinement, preserving the order in each
chart. The total number of retained slots is at most the row count. -/
private theorem select_rows (h : Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2)) :
    ∃ (m : Fin t → ℕ) (u : ∀ a, Fin (m a) ↪o Fin (k a)),
      (∑ a, m a) ≤ n ∧ Function.Surjective (fun x : Σ a, Fin (m a) => e x.1 (u x.1 x.2)) := by
  classical
  obtain ⟨s,hs⟩ := h.hasRightInverse
  let T (a : Fin t) := Finset.univ.filter (fun i : Fin (k a) => Sigma.mk a i ∈ Set.range s)
  let u (a : Fin t) := (T a).orderEmbOfFin rfl
  refine ⟨fun a => (T a).card,u,?_,?_⟩
  · have hh : Finset.univ.sigma T ⊆ Finset.univ.image s := by
      rintro ⟨a,i⟩ hi
      obtain ⟨l,hl⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hi).2).2
      exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hl⟩
    simpa [Finset.card_sigma] using (Finset.card_le_card hh).trans Finset.card_image_le
  · intro i
    have hi : (s i).2 ∈ T (s i).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,rfl⟩⟩
    have hh : (s i).2 ∈ Set.range (u (s i).1) := by
      unfold u
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j,hj⟩ := hh
    refine ⟨⟨(s i).1,j⟩,?_⟩
    change e (s i).1 (u (s i).1 j) = i
    rw [hj]
    exact hs i

private theorem chart_cost {Q : Fin n → Row 4} (h : WeakOrder Q)
    (hnn : ∀ i j, 0 ≤ M i j) (hm : ∀ j, ∃ c : Row 4, ∀ i, M i j = eval (Q i) c) :
    ∃ r : ℕ, (r : ℝ) ≤ 337 * Real.sqrt n ∧ Width M r := by
  by_cases hn : 100 ≤ n
  · obtain ⟨r,hr,hw⟩ := weak_matrix h (Matrix.of M) hnn hm
    have h₁ : Real.sqrt ↑(n-1) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
    have h₂ : 10 ≤ Real.sqrt n :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast hn)
    exact ⟨r,by linarith,hw⟩
  have h₁ : Real.sqrt n ≤ 337 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by norm_num; exact_mod_cast (by omega : n ≤ 113569)⟩
  refine ⟨n,?_,fun i a => if i = a then 1 else 0,?_,fun j => ?_⟩
  · simpa only [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] using
      mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (n : ℝ))
  · intro i a
    by_cases h : i = a <;> simp [h]
  exact ⟨_,fun i => hnn i j,fun i => by simp [ite_mul]⟩

theorem WeakCharts.width (h : WeakCharts M t) (hnn : ∀ i j, 0 ≤ M i j) :
    ∃ r : ℕ, (r : ℝ) ≤ 337 * Real.sqrt (t * (n : ℝ)) ∧ Width M r := by
  obtain ⟨k,e,h,he⟩ := h
  obtain ⟨m,u,hm,hu⟩ := select_rows h
  let b a := e a ∘ u a
  have cost (a) : ∃ r : ℕ, (r : ℝ) ≤ 337 * Real.sqrt ↑(m a) ∧ Width (M ∘ b a) r := by
    obtain ⟨Q,hQ,hc⟩ := he a
    refine chart_cost (hQ.restrict (u a)) (fun i j => hnn (b a i) j) (fun j => ?_)
    obtain ⟨c,hh⟩ := hc j
    exact ⟨c,fun i => hh (u a i)⟩
  choose w hw hw' using cost
  refine ⟨∑ a, w a,?_,width_blocks (e := b) hu hw'⟩
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum (fun i _ => hw i)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have cs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin t))
    (fun _ => zero_le_one) (fun a => Nat.cast_nonneg (α := ℝ) (m a))
  simp only [Real.sqrt_one,one_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← Nat.cast_sum] at cs
  rw [Real.sqrt_mul (by positivity)]
  exact cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm))
    (Real.sqrt_nonneg _))

/-- Exact bounded lift, in any ambient dimension, from a cover by
weakly ordered rank-four charts. No disjointness is required. -/
theorem charts_extension (hn : 0 < n) (p : Fin n → Point d) (h : WeakCharts (testColumn p) t) :
    ∃ r : ℕ, (r : ℝ) ≤ 337 * Real.sqrt (t * (n : ℝ)) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  obtain ⟨r,hr,hw⟩ := h.width fun i j => j.property i
  exact ⟨r,hr,formulation_of_test_width hn p hw⟩

/-- Translating a local test by a constant makes it globally valid.
Subtracting the constant after lifting recovers the original test. -/
theorem WeakOrder.of_submodel {m : ℕ} {Q : Fin m → Row 4} (h : WeakOrder Q)
    (p : Fin n → Point 3) (v : Fin m → Fin n)
    (hm : ∀ j : Test p, ∃ c, ∀ i, testColumn p (v i) j = eval (Q i) c) :
    WeakOrder (homogenize (p ∘ v)) := by
  apply h.of_model
  intro j
  let x i := j.val.1 (p i) + j.val.2
  let U := ∑ i, |x i|
  have hn : 0 ≤ U := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx i : 0 ≤ j.val.1 (p i) + (j.val.2 + U) := by
    rw [← add_assoc]
    have hh : |x i| ≤ U := Finset.single_le_sum (fun a _ => abs_nonneg (x a)) (Finset.mem_univ i)
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs (x i)).trans hh)
  obtain ⟨a,ha⟩ := hm ⟨(j.val.1,j.val.2 + U),hx⟩
  obtain ⟨b,hb⟩ := hm ⟨(0,U),fun _ => by simp [hn]⟩
  refine ⟨a-b,fun i => ?_⟩
  have h₁ : x (v i) + U = eval (Q i) a := by
    simpa only [x,add_assoc,testColumn] using ha i
  have h₂ : U = eval (Q i) b := by simpa [testColumn] using hb i
  change x (v i) = ∑ k, Q i k * (a k-b k)
  simp only [mul_sub,Finset.sum_sub_distrib]
  change x (v i) = eval (Q i) a - eval (Q i) b
  rw [← h₁,← h₂,add_sub_cancel_right]

/-- In three dimensions arbitrary signed charts of all valid tests
are exactly as powerful as taking weakly ordered sublists. -/
theorem weakCharts_iff (p : Fin n → Point 3) :
    WeakCharts (testColumn p) t ↔
    ∃ (k : Fin t → ℕ) (e : ∀ a, Fin (k a) → Fin n),
      Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2) ∧
      ∀ a, WeakOrder (homogenize (p ∘ e a)) := by
  constructor
  · rintro ⟨k,e,h,he⟩
    refine ⟨k,e,h,fun a => ?_⟩
    obtain ⟨Q,hQ,hc⟩ := he a
    exact hQ.of_submodel p (e a) hc
  rintro ⟨k,e,h,he⟩
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ⟨k,e,h,fun a => ⟨_,he a,fun j => ?_⟩⟩
  refine ⟨Fin.cons j.val.2 (fun k => j.val.1 (B k)),fun i => ?_⟩
  have hh : j.val.1 (p (e a i)) = ∑ k, p (e a i) k * j.val.1 (B k) := by
    have h := congrArg j.val.1 (B.sum_repr (p (e a i))).symm
    simpa only [map_sum,map_smul,smul_eq_mul,B,EuclideanSpace.basisFun_repr] using h
  unfold eval
  rw [Fin.sum_univ_succ]
  simp only [testColumn,homogenize,hh,Fin.cons_zero,Fin.cons_succ,one_mul,add_comm,
    Function.comp_apply]

/-- A single nontrivial common equation makes every maximal minor zero. -/
theorem weak_of_flat {P : Fin n → Row (d+1)} (f : TestForm (d+1))
    (hf : ∀ i, f (P i) = 0) (x : Row (d+1)) (hx : f x ≠ 0) : WeakOrder P := by
  left
  intro a
  let A := Matrix.of (P ∘ a)
  have van i : f (A i) = 0 := hf _
  have he := cramer_evaluation A x f
  simp only [van,mul_zero,Finset.sum_const_zero] at he
  exact ((mul_eq_zero.mp he).resolve_right hx).ge

namespace Prism

/-- Weak chart number at least two, even after arbitrarily enlarging
or replacing the generating list of this prism. -/
theorem min_charts {p : Fin n → Point 3} (hn : 0 < n) (hp : convexHull ℝ (Set.range p) = body)
    (h : WeakCharts (testColumn p) t) : 2 ≤ t := by
  obtain ⟨k,e,he,hw⟩ := (weakCharts_iff p).mp h
  obtain ⟨⟨a,i⟩,_⟩ := he ⟨0,hn⟩
  by_contra! hsmall
  have hs : Function.Surjective (e a) := by
    intro l
    obtain ⟨⟨b,j⟩,hj⟩ := he l
    have eq : b = a := by omega
    subst b
    exact ⟨j,hj⟩
  have hpos : 0 < k a := (Nat.zero_le i.val).trans_lt i.isLt
  exact no_weak_order hpos (by rw [hs.range_comp]; exact hp) (hw a)

/-- Each parallel pentagon is one chart. All maximal minors vanish. -/
theorem two_charts (q : Fin 10 ≃ Index) : WeakCharts (testColumn (point ∘ q)) 2 := by
  let e (a : Fin 2) (i : Fin 5) := q.symm (i,a)
  apply (weakCharts_iff _).mpr
  refine ⟨fun _ => 5,e,?_,fun a => ?_⟩
  · intro i
    exact ⟨⟨(q i).2,(q i).1⟩,q.symm_apply_apply i⟩
  let f := dotForm ![-(a.val:ℝ),0,0,1]
  have val (x z : ℝ) : f (row x z) = z - a.val := by
    change ∑ i, row x z i * (![-(a.val:ℝ),0,0,1] : Row 4) i = _
    rw [Fin.sum_univ_four]
    simp [row,sub_eq_add_neg,add_comm]
  apply weak_of_flat f _ (row 0 (a.val+1))
  · rw [val]
    norm_num
  intro i
  change f (homogenize (point ∘ (q ∘ e a)) i) = 0
  rw [hom,val]
  simp [e]

theorem exact_two :
    ∃ p : Fin 10 → Point 3, convexHull ℝ (Set.range p) = body ∧
      IsLeast {s | WeakCharts (testColumn p) s} 2 := by
  let q : Fin 10 ≃ Index := (@finProdFinEquiv 5 2).symm
  have hp : convexHull ℝ (Set.range (point ∘ q)) = body := by
    rw [q.surjective.range_comp]
    rfl
  exact ⟨_,hp,two_charts q,fun _ h => min_charts (by decide) hp h⟩

end Prism

end FixedXC.Spatial
