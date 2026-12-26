module

public import RankCompetition.TR05.BandExtension
public import RankCompetition.TR05.GroupJoin

/-!
Coefficient rows with one collision. Each of the r labels has an
independent radial slot. The angular motion uses the two collision
slots in reverse order. One linear equation fixes their common scale.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

abbrev X (I K : Type) := I → K → ℝ
abbrev Coeff (L I : Type) := L → I → ℝ
abbrev Data (L I K : Type) := X I K × Coeff L I

variable (C : Chart K Q) (H : Labels I) (e : K)

def ray (x : X I K) (i : I) : Q → ℝ :=
  if i = H.a then C.val (x H.b) else
    if i = H.b then C.der (x H.b) (x H.a) else C.val (x i)

def move (x : X I K) (i : I) : X I K →ₗ[ℝ] (Q → ℝ) :=
  if i = H.a then (C.der (x H.b)).comp (LinearMap.proj H.b) else
    if i = H.b then (C.der (x H.b)).comp (LinearMap.proj H.a) +
      (polar C (x H.b) (x H.a)).comp (LinearMap.proj H.b) else
    (C.der (x i)).comp (LinearMap.proj i)

theorem move_apply (x z : X I K) (i : I) :
    move C H x i z = if i = H.a then C.der (x H.b) (z H.b) else
    if i = H.b then C.der (x H.b) (z H.a) + C.hess (x H.b) (x H.a) (z H.b)
    else C.der (x i) (z i) := by
  by_cases h : i = H.a
  · simp [move,h]
  by_cases hb : i = H.b
  · simp only [move,H.ne.symm,ite_false,hb,ite_true];rfl
  simp [move,h,hb]

variable [Fintype I]

def row (x z : X I K) (g u : I → ℝ) : Q → ℝ :=
  ∑ i, (u i • ray C H x i + g i • move C H x i z)

def system (T : Finset I) (x : X I K) (g : Coeff L I) :
    Data L I K →ₗ[ℝ] (L → Q → ℝ) × ℝ × X I K where
  toFun p := (fun j => row C H x p.1 (g j) (p.2 j), p.1 H.a e,
    fun i => if i ∈ T then 0 else p.1 i)
  map_add' p t := by
    apply Prod.ext
    · funext j
      simp only [row,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_smul,smul_add,
        sum_add_distrib]
      abel
    refine Prod.ext rfl ?_
    funext i
    by_cases h : i ∈ T <;> simp [h]
  map_smul' a p := by
    apply Prod.ext
    · funext j
      simp only [row,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,
        smul_eq_mul,map_smul,smul_sum,smul_add,smul_smul,mul_comm a]
    refine Prod.ext rfl ?_
    funext i
    by_cases h : i ∈ T <;> simp [h]

def Test (T : Finset I) (x : X I K) (g : Coeff L I) :=
  Function.Injective (system C H e T x g)

end RankCompetition.TR05.Fan
