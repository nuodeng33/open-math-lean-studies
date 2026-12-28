import OrbitOpenRecipe
import OrbitOpenInterior

/-! The coefficient neighborhood stays inside two actual extensions of the fixed space. -/
namespace MF25.FullOrbit.Recipe
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {n r h k : ℕ} {V : Reg} {s : Recipe n ℝ[X]}

def Held (V : Reg) (p : ℝ[X]) (c : Col n) := p ∈ V ∧ ∀ i, c i ∈ V
def Limit (h : ℕ) (p : ℝ[X]) (c : Col n) := p.natDegree ≤ h ∧ ∀ i, (c i).natDegree ≤ h
structure Allowed (s : Recipe n ℝ[X]) (V : Reg) (h k : ℕ) : Prop where
  inputL : Held V s.u s.du
  inputR : Held V s.v s.dv
  read : Held V s.d s.dd
  delta : Held V s.e s.de
  finish : Held V s.w s.dw
  left : Limit h s.u s.du
  right : Limit k s.v s.dv
  bounded : StructureCompetition.PencilSelection.bounded V (h+k)

variable {p : ℝ[X]} {c : Col n}

theorem Held.run (u : Held V p c) (x : Dir n) : p + comb c x ∈ V :=
  V.add_mem u.1 (comb_mem u.2 x)

theorem Limit.bound (u : Limit h p c) (x : Dir n) :
    (p + comb c x).natDegree ≤ h :=
  (natDegree_add_le ..).trans (max_le u.1
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (u.2 i)))

theorem Allowed.body_degree (H : s.Allowed V h k) (x : Dir n) :
    (s.body x).natDegree ≤ h+k+(h+k) := by
  have hm : (s.mix x).natDegree ≤ h+k :=
    (natDegree_add_le ..).trans (max_le
      ((natDegree_mul_le).trans (Nat.add_le_add (H.left.bound x) (H.right.bound x)))
      (H.bounded _ (H.read.run x)))
  have he := H.bounded _ (H.delta.run x)
  have hw := H.bounded _ (H.finish.run x)
  exact (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_add_le ..).trans (max_le hm he))
      ((natDegree_sub_le ..).trans (max_le hm he)))) (hw.trans (Nat.le_add_right _ _)))

theorem Allowed.chart_degree (H : s.Allowed V h k) (a b c : Fin n) (t : Bool) (x : Dir n) :
    (s.chart a b c t x).natDegree ≤ h+k+(h+k) := by
  have hx : (first.action a b t x).natDegree ≤ 1 := by
    rw [first.action,natDegree_add_C]
    exact (natDegree_C_mul_le _ X).trans natDegree_X.le
  exact (natDegree_C_mul_le ..).trans
    (natDegree_comp_le.trans ((Nat.mul_le_mul (H.body_degree x) hx).trans (Nat.mul_one _).le))

theorem Allowed.chart_reach (H : s.Allowed V h k) (a b c : Fin n) (t : Bool) :
    ∀ᶠ x in 𝓝 (0 : Dir n), reach V 2 (s.chart a b c t x) := by
  have hc : Continuous (fun x : Dir n => if t then 1+x a else 1) := by
    cases t <;> simp <;> fun_prop
  have hn : (if t then 1 + (0 : Dir n) a else (1:ℝ)) ≠ 0 := by simp
  filter_upwards [hc.continuousAt.eventually (isOpen_ne.mem_nhds hn)] with x hx
  have line : FullOrbit.line V 2 (s.body x) :=
    line.two (H.inputL.run x) (H.inputR.run x) (H.read.run x) (H.delta.run x) (H.finish.run x)
  exact (line.toReach.move hx (x b)).smulC (1+x c)

#print axioms Allowed.chart_reach
#print axioms Allowed.chart_degree
end
end MF25.FullOrbit.Recipe
