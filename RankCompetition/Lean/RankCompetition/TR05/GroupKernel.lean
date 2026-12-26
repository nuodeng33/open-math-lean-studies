module

public import RankCompetition.TR05.GroupGeneric

/-!
Elimination in the residual product. The ordinary selectors remove
their own parameter motions. The displacement selector leaves one
scalar, and the pivot equation detects it in the quadratic column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Chart

variable {K Q I : Type*} [DecidableEq I]
    {C : Chart K Q} {H : Labels I} {x z : I → K → ℝ}

def hess (C : Chart K Q) (x y z : K → ℝ) (q : Q) := dd (C.mask q) x y z

theorem hess_smul (x y : K → ℝ) (t : ℝ) :
    C.hess x y (t • y) = t • C.quad x y := by
  ext q
  simp only [hess,quad,dd,d,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

@[simp] theorem hess_zero (x y : K → ℝ) : C.hess x y 0 = 0 := by
  ext; simp [hess,dd,d]

@[simp] theorem hess_pivot (x y z : K → ℝ) :
    C.hess x y z C.pivot = 0 := by simp [hess,dd,C.empty]

def Relation (C : Chart K Q) (H : Labels I) (x z : I → K → ℝ)
    (A B : ℝ) (G : I → ℝ) (a b : ℝ) (f : I → ℝ) : Prop :=
  a • C.val (x H.b) + b • C.der (x H.b) (x H.a) +
    (A • C.der (x H.b) (z H.b) +
      B • (C.der (x H.b) (z H.a) + C.hess (x H.b) (x H.a) (z H.b))) +
    (∑ i ∈ H.s, f i • C.val (x i)) +
    (∑ i ∈ H.s, G i • C.der (x i) (z i)) = 0

namespace Relation

variable {A B a b : ℝ} {G f : I → ℝ}

theorem ordinary {t : I} (h : C.Relation H x z A B G a b f)
    (hx : C.Good H x) (ht : t ∈ H.s) (ha : A = 0) (hb : B = 0)
    (hg : ∀ i ∈ H.s, G i = if i=t then 1 else 0) : z t = 0 := by
  have he : (∑ i ∈ H.s, G i • C.der (x i) (z i)) = C.der (x t) (z t) := by
    rw [sum_eq_single_of_mem t ht]
    · simp [hg t ht]
    · intro i hi he; simp [hg i hi,he]
  unfold Relation at h
  rw [he,ha,hb,zero_smul,zero_smul,add_zero,add_zero,
    ← add_sum_erase _ _ ht] at h
  have ht' := apart_iff.mp (hx.at_row t ht) (f t,z t,a,b) f (by
    change (f t • C.val (x t) + C.der (x t) (z t) +
      (a • C.val (x H.b) + b • C.der (x H.b) (x H.a))) +
      (∑ i ∈ H.s.erase t, f i • C.val (x i)) = 0
    rw [← h]
    abel)
  exact congrArg (fun w => w.2.1) ht'.1

theorem velocity (h : C.Relation H x z A B G a b f) (hx : C.Good H x)
    (ha : A = 1) (hb : B = 0) (hg : ∀ i ∈ H.s, G i = 0) :
    z H.b = -b • x H.a := by
  unfold Relation at h
  rw [sum_eq_zero (s:=H.s) (f:=fun i => G i • C.der (x i) (z i))
      (fun i hi => by simp [hg i hi]),add_zero,ha,hb,one_smul,zero_smul,add_zero] at h
  have ht := apart_iff.mp hx.at_base (a,b • x H.a + z H.b,0) f (by
    simp only [main,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,zero_smul,
      Function.comp_apply,add_zero,← add_assoc]
    exact h)
  have he : b • x H.a + z H.b = 0 := congrArg (fun w => w.2.1) ht.1
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right he

theorem pivot (h : C.Relation H x z A B G a b f) (hx : C.Good H x)
    (ha : A = 0) (hb : B = 1) (hb' : b = 0) (hz : ∀ i ∈ H.s, z i = 0)
    {t : ℝ} (ht : z H.b = t • x H.a) :
    z H.a = 0 ∧ z H.b = 0 := by
  unfold Relation at h
  rw [sum_eq_zero (s:=H.s) (f:=fun i => G i • C.der (x i) (z i))
      (fun i hi => by simp [hz i hi]),add_zero,ha,hb,hb',ht,hess_smul] at h
  have hu := apart_iff.mp hx.at_base (a,z H.a,t) f (by
    simp only [main,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply]
    simpa only [zero_smul,one_smul,zero_add,add_zero,← add_assoc] using h)
  have he : t = 0 := congrArg (fun w => w.2.2) hu.1
  exact ⟨congrArg (fun w => w.2.1) hu.1,by rw [ht,he,zero_smul]⟩

theorem last (h : C.Relation H x z A B G a b f) (hx : C.Good H x)
    (ha : z H.a = 0) (hb : z H.b = 0) (hz : ∀ i ∈ H.s, z i = 0) :
    a = 0 ∧ b = 0 ∧ ∀ i ∈ H.s, f i = 0 := by
  unfold Relation at h
  rw [sum_eq_zero (s:=H.s) (f:=fun i => G i • C.der (x i) (z i))
      (fun i hi => by simp [hz i hi]),ha,hb] at h
  have ht := apart_iff.mp hx.at_base (a,b • x H.a,0) f (by
    simp only [main,LinearMap.coe_mk,AddHom.coe_mk,map_smul,zero_smul,
      Function.comp_apply,add_zero]
    simpa using h)
  have he : b • x H.a = 0 := congrArg (fun w => w.2.1) ht.1
  refine ⟨congrArg Prod.fst ht.1, (smul_eq_zero.mp he).resolve_right ?_, ht.2⟩
  intro hne
  have h' := apart_iff.mp hx.at_base (0,0,1) 0 (by simp [main,hne])
  exact one_ne_zero (congrArg (fun w => w.2.2) h'.1 : (1:ℝ)=0)

end Relation
end Chart
end RankCompetition.TR05.Group
