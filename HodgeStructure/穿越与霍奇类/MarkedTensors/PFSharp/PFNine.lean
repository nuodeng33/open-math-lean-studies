import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Tactic.Abel

open Finset
namespace PFChannel

variable {A V M Q : Type} [AddCommGroup A] [AddCommGroup V]
  [AddCommGroup M] [AddCommGroup Q]
abbrev J := Fin 3
abbrev Family (A : Type) := J → A

/-- The following data are explicit geometric hypotheses.  No assertion about
    motivic comparison or the existence of the geometric probes is axiomatic. -/
structure Tests (A V M Q : Type) [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup M] [AddCommGroup Q] where
  d : ℤ
  p : A →+ V
  h : M →+ A
  a : A →+ M
  m : A →+ M
  ontoP : Function.Surjective p
  ontoM : Function.Surjective m
  ph : ∀ t, p (h t) = 0
  lift : ∀ t, p t = 0 → h (a t) = t
  W : AddSubgroup Q
  P : M →+ Q
  D : J → A →+ Q
  R : J → A →+ Q
  L : J → A →+ Q
  r : Q →+ M
  s : J → Q →+ V
  t : J → Q →+ V
  Pmem : ∀ x, P x ∈ W
  rP : ∀ x, r (P x) = x
  sW : ∀ i x, x ∈ W → s i x = 0
  tW : ∀ i x, x ∈ W → t i x = 0
  sD : ∀ i j x, s i (D j x) = if j=i then p x else 0
  sL : ∀ i j x, s i (L j x) = 0
  sR : ∀ i j x, s i (R j x) = 0
  tL : ∀ i j x, t i (L j x) = if j=i then p x else 0
  tR : ∀ i j x, t i (R j x) = if j=i then p x else 0
  Dh : ∀ i x, D i (h x) = 0
  Rh : ∀ i x, R i (h x) = P (-(d • x))
  LR : ∀ i x, L i x - R i x = P (m x)

variable (T : Tests A V M Q)

def value (c a b : Family A) : Q :=
  ∑ i, (T.D i (c i) + (T.L i (a i) + T.R i (b i)))

def scalar (a b : Family A) : M :=
  ∑ i, (T.m (a i) - T.d • T.a (a i+b i))

def fitted (c a b : Family A) : Prop :=
  ∀ i, T.p (c i)=0 ∧ T.p (a i + b i)=0

theorem necessary (c a b : Family A) (h : value T c a b ∈ T.W) :
    fitted T c a b := by
  have d (i : J) : T.p (c i)=0 := by
    have e := T.sW i _ h
    simpa [value,map_sum,T.sD,T.sL,T.sR] using e
  have z (i : J) : T.D i (c i)=0 := by
    rw [←T.lift _ (d i),T.Dh]
  intro i
  refine ⟨d i,?_⟩
  have e := T.tW i _ h
  simpa [value,map_sum,z,T.tL,T.tR,Finset.sum_add_distrib] using e

theorem row (i : J) (c a b : A)
    (hc : T.p c=0) (hab : T.p (a+b)=0) :
    T.D i c + (T.L i a + T.R i b) = T.P (T.m a - T.d • T.a (a+b)) := by
  have hd : T.D i c=0 := by rw [←T.lift _ hc,T.Dh]
  have hr : T.R i (a+b) = T.P (-(T.d • T.a (a+b))) := by
    rw [← T.Rh,T.lift _ hab]
  calc
    _ = (T.L i a-T.R i a) + T.R i (a+b) := by rw [hd,map_add];abel
    _ = _ := by rw [T.LR,hr,←map_add,sub_eq_add_neg]

theorem construct (c a b : Family A) (h : fitted T c a b) :
    value T c a b = T.P (scalar T a b) := by
  unfold value scalar
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => row T i _ _ _ (h i).1 (h i).2

theorem exactFit (c a b : Family A) :
    value T c a b ∈ T.W ↔ fitted T c a b := by
  refine ⟨necessary T c a b,?_⟩
  intro h
  rw [construct T c a b h]
  exact T.Pmem _

theorem kernel (c a b : Family A) :
    value T c a b = 0 ↔ fitted T c a b ∧ scalar T a b=0 := by
  constructor
  · intro h
    have f := necessary T c a b (by rw [h];exact T.W.zero_mem)
    refine ⟨f,?_⟩
    rw [←T.rP (scalar T a b),←construct T c a b f,h,map_zero]
  · rintro ⟨h,r⟩
    rw [construct T c a b h,r,map_zero]

theorem injectiveOnImage (c a b : Family A) (h : value T c a b ∈ T.W)
    (r : T.r (value T c a b) = 0) : value T c a b=0 := by
  have f := necessary T c a b h
  rw [construct T c a b f,T.rP] at r
  exact (kernel T c a b).mpr ⟨f,r⟩

theorem onto (v w : Family V) (x : M) :
    ∃ c a b : Family A, (∀ i, T.p (c i)=v i) ∧
       (∀ i, T.p (a i+b i)=w i) ∧ scalar T a b=x := by
  choose c hc using fun i => T.ontoP (v i)
  choose l hl using fun i => T.ontoP (w i)
  obtain ⟨y,hy⟩ := T.ontoM (x + ∑ i, T.d • T.a (l i))
  let a : Family A := fun i => if i=0 then y else 0
  let b : Family A := fun i => l i - a i
  have e (i : J) : a i + b i=l i := by unfold b;abel
  refine ⟨c,a,b,hc,fun i => by rw [e,hl],?_⟩
  unfold scalar
  simp only [e,Finset.sum_sub_distrib]
  have v0 : (∑ i, T.m (a i)) = T.m y := by simp [a,apply_ite T.m]
  rw [v0,hy,add_sub_cancel_right]

theorem subtractValue (c a b c' a' b' : Family A) :
    value T (c-c') (a-a') (b-b') = value T c a b-value T c' a' b' := by
  unfold value
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,map_sub]
  abel

theorem subtractScalar (a b a' b' : Family A) :
    scalar T (a-a') (b-b')=scalar T a b-scalar T a' b' := by
  unfold scalar
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  rw [show a i-a' i+(b i-b' i)=a i+b i-(a' i+b' i) by abel]
  rw [map_sub,map_sub,zsmul_sub]
  abel

theorem classification (c a b c' a' b' : Family A) :
    value T c a b=value T c' a' b' ↔
        (∀ i, T.p (c i)=T.p (c' i) ∧ T.p (a i+b i)=T.p (a' i+b' i)) ∧
         scalar T a b=scalar T a' b' := by
  rw [←sub_eq_zero,←subtractValue,kernel,subtractScalar,sub_eq_zero]
  apply and_congr_left'
  unfold fitted
  apply forall_congr'
  intro i
  simp only [Pi.sub_apply]
  rw [show a i-a' i+(b i-b' i)=a i+b i-(a' i+b' i) by abel]
  rw [map_sub,map_sub,sub_eq_zero,sub_eq_zero]

end PFChannel
