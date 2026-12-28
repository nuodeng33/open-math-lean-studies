module

public import StructureCompetition.BinaryForms.Multiplicity
public import Mathlib.Algebra.Order.ToIntervalMod

/-! Projective root witnesses of arbitrary finite multiplicity and their transport between half-open charts. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {P : ℝ[X]} {f : ℝ → ℝ} {a b t : ℝ}
  {S : Finset ℝ} {w : ℝ → ℕ}

def chart (a : ℝ) := toIocMod pi_pos a

theorem chart_mem (a t : ℝ) : chart a t∈Ioc a (a+π) := toIocMod_mem_Ioc pi_pos _ _

theorem chart_shift (a t : ℝ) : ∃ j : ℤ, t=chart a t+j • π :=
  ((toIocMod_eq_iff pi_pos).mp (show toIocMod pi_pos a t=chart a t from rfl)).2

theorem chart_self (ht : t∈Ioc a (a+π)) : chart a t=t :=
  (toIocMod_eq_iff pi_pos).mpr ⟨ht,0,by simp⟩

theorem chart_chart (a b t : ℝ) : chart a (chart b t)=chart a t := by
  obtain ⟨j,hj⟩ := chart_shift b t
  conv_rhs => rw [hj]
  exact (toIocMod_add_zsmul pi_pos _ _ _).symm

theorem chart_inj (hs : ∀ t∈S, t∈Ioc a (a+π)) (b : ℝ) :
    Set.InjOn (chart b) (↑S : Set ℝ) := by
  intro x hx y hy he
  have eq := congrArg (chart a) he
  rwa [chart_chart,chart_chart,chart_self (hs x hx),chart_self (hs y hy)] at eq

theorem trace_shift (d : ℕ) (P : ℝ[X]) (t : ℝ) (j : ℤ) :
    traceForm d P (t+j • π)=((-1:ℝ)^j)^d * traceForm d P t := by
  rw [zsmul_eq_mul,traceForm,cos_add_int_mul_pi,sin_add_int_mul_pi,hom_scale,traceForm]

theorem order_shift (hp : Form d P) (t : ℝ) (j : ℤ) (n : ℕ) :
    Vanishes (traceForm d P) (t+j • π) n ↔ Vanishes (traceForm d P) t n := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    have he : deriv (traceForm d P)=traceForm d (rotor d P) :=
      funext fun x => (trace_derivative hp x).deriv
    rw [Vanishes,Vanishes,he,ih hp.rotor,trace_shift,
      mul_eq_zero,or_iff_right (pow_ne_zero _ (zpow_ne_zero _ (by norm_num : (-1:ℝ)≠0)))]

structure Marks (f : ℝ → ℝ) (a : ℝ) (S : Finset ℝ) (w : ℝ → ℕ) : Prop where
  loc : ∀ t∈S, t∈Ioc a (a+π)
  pos : ∀ t∈S, 0<w t
  root : ∀ t∈S, Vanishes f t (w t)

def RootMass (f : ℝ → ℝ) (n : ℕ) :=
  ∃ a S w, Marks f a S w ∧ n≤∑ t∈S, w t

theorem RootMass.of_orders (hs : ∀ t∈S, t∈Ioc a (a+π))
    (hw : ∀ t∈S, Vanishes f t (w t)) (hn : n≤∑ t∈S, w t) : RootMass f n := by
  refine ⟨a,S.filter (fun t => 0<w t),w,
    ⟨fun _ ht => hs _ (Finset.mem_filter.mp ht).1,
      fun _ ht => (Finset.mem_filter.mp ht).2,fun _ ht => hw _ (Finset.mem_filter.mp ht).1⟩,?_⟩
  rwa [Finset.sum_filter_of_ne (fun _ _ h => Nat.pos_of_ne_zero h)]

theorem RootMass.at_chart (h : RootMass (traceForm d P) n) (hp : Form d P) (b : ℝ) :
    ∃ S w, Marks (traceForm d P) b S w ∧ n≤∑ t∈S, w t := by
  obtain ⟨a,S,w,hm,hn⟩ := h
  refine ⟨S.image (chart b),fun y => w (chart a y),⟨?_,?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact chart_mem _ _
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    rw [chart_chart,chart_self (hm.loc _ ht)]
    exact hm.pos _ ht
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    rw [chart_chart,chart_self (hm.loc _ ht)]
    obtain ⟨j,hj⟩ := chart_shift b t
    rw [←order_shift hp _ j,←hj]
    exact hm.root _ ht
  rw [Finset.sum_image (chart_inj hm.loc b)]
  exact hn.trans_eq (Finset.sum_congr rfl (fun t ht => by rw [chart_chart,chart_self (hm.loc _ ht)]))

end
end StructureCompetition.BinaryForms
