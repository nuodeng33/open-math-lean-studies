module

public import RankCompetition.TR05.FanPolar
public import RankCompetition.TR05.FanDecode

/-!
The distinct base rays and the velocity ray are independent before
filling the inactive labels. The two affine directions are read at
the origin and at one of its neighbors.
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

open Vertices
variable (H : Labels I) (U : Finset I)

def simple := (U.erase H.a).erase H.b

theorem simple_mem (i : I) : i ∈ simple H U ↔ i ≠ H.b ∧ i ≠ H.a ∧ i ∈ U := by
  simp [simple]

theorem keep_simple : keep H U = insert H.a (insert H.b (simple H U)) := by
  ext i
  simp only [keep,mem_insert,simple_mem]
  tauto

variable (C : Chart K Q) (a : I → Q) (e f : K)

def config (i : I) : K → ℝ :=
  if i = H.a then motion e f else if i = H.b then 0 else lift C (a i)

theorem config_a : config H C a e f H.a = motion e f := by simp [config]
theorem config_b : config H C a e f H.b = 0 := by simp [config,H.ne.symm]

theorem ray_a : ray C H (config H C a e f) H.a = point C C.pivot := by
  have hx : lift C C.pivot = 0 := by funext i; simp [lift,C.empty]
  simp [ray,Vertices.point,hx,config_b]

theorem ray_b : ray C H (config H C a e f) H.b =
    point C (C.site e) - point C C.pivot + (point C (C.site f) - point C C.pivot) := by
  simp only [ray,H.ne.symm,ite_false,ite_true,config_b,config_a,motion,map_add,origin_ray]

theorem ray_ordinary {i : I} (hi : i ∈ simple H U) :
    ray C H (config H C a e f) i = point C (a i) := by
  obtain ⟨h₁,h₂,_⟩ := (simple_mem H U i).mp hi
  simp [ray,config,h₁,h₂,Vertices.point]

structure Separated : Prop where
  ne : e ≠ f
  unique : Set.InjOn a (simple H U : Set I)
  origin : ∀ i ∈ simple H U, a i ≠ C.pivot
  left : ∀ i ∈ simple H U, a i ≠ C.site e
  right : ∀ i ∈ simple H U, a i ≠ C.site f

variable [Fintype Q] {C H U e f a}

theorem Separated.independent (h : Separated H U C a e f) :
    IndependentOn C H (keep H U) (config H C a e f) := by
  intro u hu
  have hs : H.a ∉ insert H.b (simple H U) := by simp [simple_mem,H.ne]
  have ht : H.b ∉ simple H U := by simp [simple_mem]
  rw [keep_simple,sum_insert hs,sum_insert ht,ray_a,ray_b,
    sum_congr rfl (fun i hi => congrArg (u i • ·) (ray_ordinary H U C a e f hi))] at hu
  let d (q : Q) := extend C (fun j => if j=q then (1:ℝ) else 0)
  have he (q : Q) := congrArg (d q) hu
  simp only [d,map_add,map_smul,map_sum,map_sub,extend_apply,map_zero,smul_eq_mul] at he
  have hm (i) (hi : i ∈ simple H U) : u i = 0 := by
    have hk := he (a i)
    rw [sum_eq_single_of_mem i hi] at hk
    · simpa [(h.origin i hi).symm,(h.left i hi).symm,(h.right i hi).symm] using hk
    intro j hj hn
    simp [show a j ≠ a i from fun h' => hn (h.unique hj hi h')]
  have hp : C.pivot ≠ C.site e := fun eq => by
    have hj := congrArg C.mask eq
    rw [C.empty,C.single] at hj
    exact (singleton_nonempty e).ne_empty hj.symm
  have hf : C.site f ≠ C.site e := fun eq => by
    have hj := congrArg C.mask eq
    simp [C.single,h.ne.symm] at hj
  have hb : u H.b = 0 := by
    have hh := he (C.site e)
    rw [sum_eq_zero (fun i hi => by rw [hm i hi,zero_mul])] at hh
    simpa [hp,hf] using hh
  have ha : u H.a = 0 := by
    have hh := he C.pivot
    rw [sum_eq_zero (fun i hi => by rw [hm i hi,zero_mul])] at hh
    simpa [hb] using hh
  intro i hi
  rw [keep_simple,mem_insert,mem_insert] at hi
  rcases hi with rfl|rfl|hi
  · exact ha
  · exact hb
  exact hm i hi

end RankCompetition.TR05.Fan
