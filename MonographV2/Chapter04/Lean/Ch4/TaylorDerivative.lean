import DropUnion.TaylorDropModel
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Chapter 4 §4.7. Differentiate the actual 33-variable wire, using
the same dyadic interval slopes as in the existence certificate. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open MatrixCertificates.Dyadic Cubic32
open scoped Matrix
noncomputable section

def unit (j : Fin 33) : V 33 := fun i => if i=j then 1 else 0

def derivativeAt (x : V 33) (a : Jet 33) (f : V 33 → ℝ) : Prop :=
  a.val.Mem (f x) ∧ ∃ L : V 33 →L[ℝ] ℝ, HasStrictFDerivAt f L x ∧
    ∀ j, (a.slope j).Mem (L (unit j))

variable {x : V 33} {a b : Jet 33} {f g : V 33 → ℝ}

theorem derivativeAt.const {r : ℝ} {i : I} (hr : i.Mem r) :
    derivativeAt x ⟨i,fun _ => 0⟩ (fun _ => r) :=
  ⟨hr,0,hasStrictFDerivAt_const _ _,fun _ => I.mem_zero⟩

theorem derivativeAt.add (hf : derivativeAt x a f) (hg : derivativeAt x b g) :
    derivativeAt x (a+b) (f+g) := by
  obtain ⟨ha,L,hL,h⟩ := hf
  obtain ⟨hb,M,hM,k⟩ := hg
  exact ⟨ha.add hb,L+M,hL.add hM,fun j => (h j).add (k j)⟩

theorem derivativeAt.mul (hf : derivativeAt x a f) (hg : derivativeAt x b g) :
    derivativeAt x (a*b) (f*g) := by
  obtain ⟨ha,L,hL,h⟩ := hf
  obtain ⟨hb,M,hM,k⟩ := hg
  refine ⟨ha.mul hb,_,hL.mul hM,fun j => ?_⟩
  change ((a.slope j)*b.val + a.val*(b.slope j)).Mem
    (f x * M (unit j) + g x * L (unit j))
  rw [add_comm (f x * _),mul_comm (g x)]
  exact ((h j).mul hb).add (ha.mul (k j))

theorem input_derivative {d : Box} (hx : x ∈ domain d) (k : Fin 35) :
    derivativeAt x (inputJet d k) (fun w => par d w k) := by
  refine ⟨(input_cover d k).value _ hx,?_⟩
  cases he : d.slot k with
  | none =>
    simp only [inputJet,he,par]
    exact ⟨0,hasStrictFDerivAt_const _ _,fun _ => I.mem_zero⟩
  | some j =>
    simp only [inputJet,he,par]
    refine ⟨_,(hasStrictFDerivAt_const (scaled (d.center k)) x).add
      (hasStrictFDerivAt_apply (𝕜:=ℝ) j x),fun i => ?_⟩
    change (0 + if i=j then (1:I) else 0).Mem (0 + unit i j)
    apply I.mem_zero.add
    by_cases h : i=j
    · subst i
      simpa [unit] using I.mem_one
    simpa [unit,h,Ne.symm h] using I.mem_zero

theorem row_derivative (s : Rank32.Shape) {d : Box} (hx : x ∈ domain d) (i : Fin 33) :
    derivativeAt x (chartShape s (inputJet d) i) (fun w => chartShape s (par d w) i) := by
  let params (k : Fin 35) : V 33 → ℝ := fun w => par d w k
  have h := chartShape_rel (derivativeAt x) (derivativeAt.const I.mem_zero)
    (derivativeAt.const I.mem_one)
    (fun {_ _ _ _} hu hv => hu.add hv) (fun {_ _ _ _} hu hv => hu.mul hv)
    s (inputJet d) params (input_derivative hx) i
  have eq : chartShape s params i = (fun w => chartShape s (par d w) i) := by
    funext w
    exact chartShape_rel (fun (f : V 33 → ℝ) (a : ℝ) => f w = a) rfl rfl
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· + ·) h1 h2)
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· * ·) h1 h2)
      s params (par d w) (fun _ => rfl) i
  rwa [eq] at h

theorem matrix_coordinates (D : V 33 →L[ℝ] V 33) :
    lin (fun i j => D (unit j) i) = D.toLinearMap := by
  apply LinearMap.ext
  intro v
  have hv : ∑ j, v j • unit j = v := by
    ext i
    simp [Finset.sum_apply,unit,mul_ite]
  have he : ∑ j, v j • D (unit j) = D v := by
    simp_rw [←map_smul]
    rw [←map_sum,hv]
  funext i
  change dotR (fun j => D (unit j) i) v = D v i
  rw [←he,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

theorem injective_of_intervals {T : RI 33} {S : RM 33}
    (r : Fin 33 → Fin 33 → ℤ)
    (hb : ∀ i, rowBound (errI (fun k j => I.point (r k j)) T i) < scale)
    (hs : ∀ i j, (T i j).Mem (S i j)) :
    Function.Injective (lin S) := by
  let R : RM 33 := fun i j => scaled (r i j)
  let rI : RI 33 := fun i j => I.point (r i j)
  have hr : ∀ i j, (rI i j).Mem (R i j) := fun _ _ => I.mem_point _
  intro u v huv
  by_contra hne
  have hd := dist_pos.mpr hne
  have hev : lin (1 - R * S) (u-v) = u-v := by
    change (1 - R * S) *ᵥ (u-v) = u-v
    have hz : S *ᵥ (u-v) = 0 := (map_sub (lin S) u v).trans (by rw [huv,sub_self])
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,sub_zero]
  have hlt : ‖u - v‖ < dist u v := by
    refine (pi_norm_lt_iff hd).mpr ?_
    intro i
    have hi := correction_bound hr hs u v i
    rw [hev] at hi
    rw [Real.norm_eq_abs]
    apply hi.trans_lt
    apply mul_lt_of_lt_one_left hd
    apply (div_lt_one I.scale_pos).mpr
    exact_mod_cast hb i
  exact (lt_irrefl _ (by rwa [dist_eq_norm] at hlt : ‖u-v‖ < ‖u-v‖))

def chart (s : Rank32.Shape) (d : Box) (w : V 33) : V 33 := chartShape s (par d w)

theorem regular_chart (s : Rank32.Shape) {d : Box} (hx : x ∈ domain d)
    (r : Fin 33 → Fin 33 → ℤ) (T : RI 33)
    (hT : ∀ i, (chartShape s (inputJet d) i).slope = T i)
    (hb : ∀ i, rowBound (errI (fun k j => I.point (r k j)) T i) < scale) :
    ∃ e : V 33 ≃L[ℝ] V 33, HasStrictFDerivAt (chart s d) (e : V 33 →L[ℝ] V 33) x := by
  choose A hA hA' using fun i => (row_derivative s hx i).2
  let D := ContinuousLinearMap.pi A
  have hD : HasStrictFDerivAt (chart s d) D x := hasStrictFDerivAt_pi.mpr hA
  have hmem (i j : Fin 33) : (T i j).Mem (D (unit j) i) := by
    rw [←hT]
    exact hA' i j
  have hi : Function.Injective D.toLinearMap := by
    rw [←matrix_coordinates D]
    exact injective_of_intervals r hb hmem
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  exact ⟨e,hD⟩

#print axioms unit
#print axioms derivativeAt
#print axioms derivativeAt.const
#print axioms derivativeAt.add
#print axioms derivativeAt.mul
#print axioms input_derivative
#print axioms row_derivative
#print axioms matrix_coordinates
#print axioms injective_of_intervals
#print axioms chart
#print axioms regular_chart
end
end MultiplicationBudget.DropUnion.LowFlags
