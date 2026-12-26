import FirstSliceMinors019
import FirstFour019
import Mathlib.Algebra.EuclideanDomain.Basic

/-! Eliminate h in the nonzero-f chart, and v on both parts of f=0.
The exceptional value of D must not be counted as a root of the
original equations. We therefore check divisibility by a power of D,
with a positive exponent even when every test polynomial is zero. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 3300000
set_option maxRecDepth 25000

variable {K : Type} [Field K]

private theorem root_product (p : K[X]) (s : Multiset K)
    (h : ∀ y ∈ s, ev y p = 0) :
    (s.map (fun y => Polynomial.X - Polynomial.C y)).prod ∣ p^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ']
    have hd : Polynomial.X-Polynomial.C y ∣ p :=
      Polynomial.dvd_iff_isRoot.mpr (h y (by simp))
    exact mul_dvd_mul hd (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))

theorem root_inclusion [IsAlgClosed K] (g p : K[X]) :
    (∀ y, ev y g=0 → ev y p=0) ↔ g ∣ p^(g.natDegree+1) := by
  constructor
  · intro h
    by_cases hg : g=0
    · have hp : p=0 := by
        apply Polynomial.funext
        intro y
        rw [Polynomial.eval_zero]
        exact h y (by rw [hg,map_zero])
      rw [hp,zero_pow (Nat.succ_ne_zero _)]
      exact dvd_zero _
    have hs := IsAlgClosed.splits g
    have hd : g ∣ p^g.roots.card := by
      conv_lhs => rw [hs.eq_prod_roots]
      rw [Polynomial.C_mul_dvd (Polynomial.leadingCoeff_ne_zero.mpr hg)]
      exact root_product _ _ fun y hy => h y (Polynomial.isRoot_of_mem_roots hy)
    rw [←hs.natDegree_eq_card_roots] at hd
    exact hd.trans (pow_dvd_pow _ (Nat.le_succ _))
  · rintro ⟨q,hq⟩ y hy
    have he := congrArg (ev y) hq
    rw [map_pow,map_mul,hy,zero_mul] at he
    exact Classical.byContradiction fun hn => pow_ne_zero _ hn he

def gcdRows {ι : Type} (f : ι → K[X]) (s : List ι) : K[X] := by
  classical
  exact s.foldr (fun i p => EuclideanDomain.gcd (f i) p) 0

theorem divides_gcdRows {ι : Type} (f : ι → K[X]) (s : List ι) (r : K[X]) :
    r ∣ gcdRows f s ↔ ∀ i ∈ s, r ∣ f i := by
  classical
  induction s with
  | nil => simp [gcdRows]
  | cons i s ih =>
    change r ∣ EuclideanDomain.gcd (f i) (gcdRows f s) ↔ _
    rw [List.forall_mem_cons,←ih]
    exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
      h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
      fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩

theorem eval_gcd_zero {ι : Type} [Fintype ι] (f : ι → K[X]) (y : K) :
    ev y (gcdRows f Finset.univ.toList)=0 ↔ ∀ i, ev y (f i)=0 := by
  have st (q : K[X]) : ev y q=0 ↔ Polynomial.X-Polynomial.C y ∣ q :=
    Polynomial.dvd_iff_isRoot.symm
  simp only [st,divides_gcdRows,Finset.mem_toList,Finset.mem_univ,forall_const]

variable (a : Slice K)

def common := gcdRows a.testPoly Finset.univ.toList
def excluded := a.common ∣ a.den^(a.common.natDegree+1)
def passes := a.x ≠ 0 ∧ ¬ a.excluded

theorem common_root (y : K) :
    ev y a.common=0 ↔ ∀ i, ev y (a.testPoly i)=0 := eval_gcd_zero _ _

theorem ev_var (y : K) : ev y Polynomial.X=y := by
  change Polynomial.eval y Polynomial.X=y
  exact Polynomial.eval_X

def primary (d x f : K) : Slice K :=
  ⟨d,x,f,Polynomial.X,
    -(Polynomial.C (coeffH d x)*Polynomial.X+Polynomial.C (restE d x))*
        Polynomial.C ((11*f)⁻¹)⟩

def secondary (d x : K) : Slice K :=
  ⟨d,x,0,Polynomial.C (-restE d x/coeffH d x),Polynomial.X⟩

def exceptional (x h : K) : Slice K :=
  ⟨15*x+20,x,0,Polynomial.C h,Polynomial.X⟩

theorem on_primary (w : Fin 4 → K) :
    (primary (w 0) (w 1) (w 2)).five (w 3) = openF w := by
  simp only [primary,five,openF,ev_var,ev_const,map_mul,map_neg,map_add,div_eq_mul_inv]

theorem on_secondary (w : Fin 3 → K) :
    (secondary (w 0) (w 1)).five (w 2) = openH w := by
  simp only [secondary,five,openH,ev_var,ev_const]

theorem on_exceptional (w : Fin 3 → K) :
    (exceptional (w 0) (w 1)).five (w 2) = cornerH w := by
  simp only [exceptional,five,cornerH,ev_var,ev_const]

def ThreeOrFewer (K : Type) [Field K] : Prop :=
  (∃ d x f : K, f≠0 ∧ (primary d x f).passes) ∨
  (∃ d x : K, coeffH d x≠0 ∧ (secondary d x).passes) ∨
  (∃ x h : K, x^2=3 ∧ (exceptional x h).passes)

variable [CharP K 31] [IsAlgClosed K]

theorem slice_criterion :
    (∃ y : K, reducedTest (a.five y)) ↔ a.passes := by
  rw [passes,excluded,←root_inclusion]
  constructor
  · rintro ⟨y,hx,hd,hc⟩
    have hr : ev y a.common=0 :=
      (a.common_root y).mpr ((a.checked_iff y hd).mp hc)
    refine ⟨hx,fun h => hd ?_⟩
    exact (a.eval_den y).symm.trans (h y hr)
  · rintro ⟨hx,h⟩
    by_contra hn
    apply h
    intro y hy
    rw [a.eval_den]
    by_contra hd
    exact hn ⟨y,hx,hd,(a.checked_iff y hd).mpr ((a.common_root y).mp hy)⟩

theorem primary_criterion :
    (∃ w : Fin 4 → K, w 2≠0 ∧ reducedTest (openF w)) ↔
    (∃ d x f : K, f ≠ 0 ∧ (primary d x f).passes) := by
  constructor
  · rintro ⟨w,hf,h⟩
    exact ⟨w 0,w 1,w 2,hf,(slice_criterion _).mp ⟨w 3,by rw [on_primary w]; exact h⟩⟩
  · rintro ⟨d,x,f,hf,h⟩
    obtain ⟨y,hy⟩ := (slice_criterion _).mpr h
    exact ⟨![d,x,f,y],hf,by rw [←on_primary]; exact hy⟩

theorem secondary_criterion :
    (∃ w : Fin 3 → K, coeffH (w 0) (w 1)≠0 ∧ reducedTest (openH w)) ↔
    (∃ d x : K, coeffH d x ≠ 0 ∧ (secondary d x).passes) := by
  constructor
  · rintro ⟨w,hf,h⟩
    exact ⟨w 0,w 1,hf,(slice_criterion _).mp ⟨w 2,by rw [on_secondary w]; exact h⟩⟩
  · rintro ⟨d,x,hf,h⟩
    obtain ⟨y,hy⟩ := (slice_criterion _).mpr h
    exact ⟨![d,x,y],hf,by rw [←on_secondary]; exact hy⟩

theorem exceptional_criterion :
    (∃ w : Fin 3 → K, w 0^2=3 ∧ reducedTest (cornerH w)) ↔
    (∃ x h : K, x^2=3 ∧ (exceptional x h).passes) := by
  constructor
  · rintro ⟨w,hf,h⟩
    exact ⟨w 0,w 1,hf,(slice_criterion _).mp ⟨w 2,by rw [on_exceptional w]; exact h⟩⟩
  · rintro ⟨x,h,hf,hh⟩
    obtain ⟨y,hy⟩ := (slice_criterion _).mpr hh
    exact ⟨![x,h,y],hf,by rw [←on_exceptional]; exact hy⟩

theorem open_three_criterion :
    (∃ z : ℕ → K, equations z ∧ z 1 ≠ 0 ∧ D z ≠ 0) ↔ ThreeOrFewer K := by
  rw [open_equivalence,test_four,FourOrFewer,
    primary_criterion,secondary_criterion,exceptional_criterion,ThreeOrFewer]

#print axioms root_inclusion
#print axioms common_root
#print axioms slice_criterion
#print axioms primary_criterion
#print axioms secondary_criterion
#print axioms exceptional_criterion
#print axioms open_three_criterion
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
