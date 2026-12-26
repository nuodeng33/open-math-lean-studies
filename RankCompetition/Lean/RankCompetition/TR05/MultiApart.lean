module

public import RankCompetition.TR05.MultiRow

/-!
Separate simple columns from a selected collection of tangent blocks.
Open rank conditions let us use different witnesses for different rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {I K Q : Type} {D : Type} [AddCommGroup D] [Module ℝ D]


variable (C : Chart K Q)

def Clear (B : D →ₗ[ℝ] (Q → ℝ)) (J L : Finset I) (x : I → K → ℝ) :=
  Apart (B.coprod (family C J x)) L (C.val ∘ x)

theorem family_apply (J : Finset I) (x : I → K → ℝ) (z : I → Piece K) :
    family C J x (fun i => z i) = ∑ i ∈ J, tang C (x i) (z i) := by
  change (∑ i : J, tang C (x i) (z i)) = _
  exact (sum_subtype J (fun _ => Iff.rfl) (fun i => tang C (x i) (z i))).symm

variable {C : Chart K Q} {B : D →ₗ[ℝ] (Q → ℝ)} {J L : Finset I} {x : I → K → ℝ}

theorem Clear.use (h : Clear C B J L x) (u : D) (f : I → ℝ) (z : I → K → ℝ)
    (he : B u + ∑ i ∈ J, tang C (x i) (f i,z i) + ∑ i ∈ L, f i • C.val (x i) = 0) :
    u = 0 ∧ ∀ i ∈ J, z i = 0 := by
  rw [← family_apply C J x (fun i => (f i,z i))] at he
  have hh := (apart_iff.mp h (u,fun i => (f i,z i)) f he).1
  exact ⟨congrArg Prod.fst hh,fun i hi =>
    congrArg Prod.snd (congrFun (congrArg Prod.snd hh) ⟨i,hi⟩)⟩

variable [Fintype K] [Fintype Q] [FiniteDimensional ℝ D]

set_option maxHeartbeats 550000 in
theorem general_clear (C : Chart K Q) (B : D →ₗ[ℝ] (Q → ℝ))
    (hd : Disjoint J L)
    (hv : (∃ y, Function.Injective (B.coprod (family C J y))))
    (hm : finrank ℝ D + J.card * (Fintype.card K + 1) + L.card ≤ Fintype.card Q) :
    General (fun x => Clear C B J L x) := by
  obtain ⟨y,hy⟩ := hv
  obtain ⟨w,hw⟩ := free_points (s:=L) C.val C.spans hy (by
    rw [finrank_prod,finrank_pi_fintype,finrank_pi]
    simp only [Piece,finrank_prod,Module.finrank_self,finrank_pi,
      sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    rw [Nat.add_comm 1]
    exact hm)
  let a (i : I) := if i ∈ J then y i else w i
  have he : family C J a = family C J y := by
    apply LinearMap.ext
    intro z
    change (∑ i : J, tang C (a i) (z i)) = (∑ i : J, tang C (y i) (z i))
    exact sum_congr rfl fun i _ => by simp [a,i.property]
  have ht : Clear C B J L a := by
    unfold Clear
    rw [he]
    apply hw.congr
    intro i hi
    have hn : i ∉ J := fun h => disjoint_left.mp hd h hi
    simp [a,hn]
  refine general_apart (L:=fun x => B.coprod (family C J x)) (s:=L)
    (f:=fun x => C.val ∘ x) (a:=a) ?_ (fun i => C.poly_val (PMap.proj i)) ht
  intro v
  change PMap (fun x : I → K → ℝ => B v.1 + ∑ i : J, tang C (x i) (v.2 i))
  refine (PMap.const _).add (PMap.sum univ
    (z:=fun (i : J) (x : I → K → ℝ) => tang C (x i.val) (v.2 i)) ?_)
  intro i _
  exact (PMap.smul (IsPoly.const (v.2 i).1) (C.poly_val (PMap.proj i.val))).add
    (C.poly_der (PMap.proj i.val) (PMap.const (v.2 i).2))

end Growth
end RankCompetition.TR05.Group
