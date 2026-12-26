module

public import RankCompetition.TR05.GrowthPerm
public import RankCompetition.TR05.GrowthInduction

/-!
Independent logarithmic derivative columns after quotienting by any
fixed space in the Segre tensor ambient space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}


variable (p : Full n)

def liftData (z : TangentData p S) : ℝ × Raw n S :=
  (z.1, fun i j => if h : j = p i then 0 else z.2 ⟨i,j,h⟩)

theorem rpoly (v : TangentData p S) : PMap (fun x : Raw n S => reduced p x v) :=
  law_poly (liftData p v)

theorem small_law (x : Fin k → Raw n S) :
    (assemble (reduced p) x).range ≤ (assemble law x).range := by
  rintro _ ⟨z,rfl⟩
  exact ⟨fun i => liftData p (z i),rfl⟩

theorem no_fixed (h : k * (Fintype.card (Coord p S) + 1) < Fintype.card (Cell n S)) :
    NoCommon (reduced (S:=S) p) k := by
  intro v hv
  exact no_common p h v (hv.mono fun x hx => small_law p x hx)

theorem sum_mask (q : Cell n S) (z : Coord p S → ℝ) :
    (∑ i ∈ mask p S q, z i) = ∑ i : S, if h : q i = p i then 0 else z ⟨i,q i,h⟩ := by
  let g (i : S) := if h : q i = p i then (0:ℝ) else z ⟨i,q i,h⟩
  have he : ∑ i ∈ moved p S q, g i = ∑ i, g i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have h : q i = p i := by simpa [moved] using hi
    simp [g,h]
  change _ = ∑ i, g i
  rw [← he]
  obtain ⟨h₁,h₂,h₃⟩ := bij p S q
  refine sum_nbij (fun i : Coord p S => i.1) (fun i hi => h₁ hi) h₂ h₃ ?_
  rintro ⟨i,v⟩ hi
  have hh : q i = v.val := (mem_mask ..).mp hi
  simp [g,hh,v.property]

theorem reduced_apply (x : Raw n S) (v : TangentData p S) (q : Cell n S) :
    reduced p x v q = prodCell x q * (v.1 + ∑ i ∈ mask p S q, v.2 i) := by
  rw [sum_mask]
  rfl

theorem single_injective : Function.Injective (reduced (S:=S) p 1) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  let C := chart p S
  have hh (q : Cell n S) : v.1 + ∑ i ∈ C.mask q, v.2 i = 0 := by
    have := congrFun hv q
    rw [reduced_apply] at this
    simpa only [C,chart,prodCell,Pi.one_apply,prod_const_one,one_mul,Pi.zero_apply] using this
  have ht : v.1 = 0 := by simpa [C.empty] using hh C.pivot
  exact Prod.ext ht (funext fun i => by simpa [ht,C.single] using hh (C.site i))

def Nonvanishing (x : Raw n S) : Prop := ∀ i j, x i j ≠ 0

theorem general_nonzero :
    General (fun x : Fin k → Raw n S => ∀ i, Nonvanishing (x i)) := by
  let f (x : Fin k → Raw n S) := ∏ i : Fin k, ∏ j : S, ∏ u : Fin (n j), x i j u
  have hp : IsPoly f := by
    apply poly_product univ (z:=fun i (x : Fin k → Raw n S) => ∏ j : S, ∏ u, x i j u)
    intro i _
    apply poly_product univ (z:=fun j (x : Fin k → Raw n S) => ∏ u, x i j u)
    intro j _
    exact poly_product univ (z:=fun u (x : Fin k → Raw n S) => x i j u) fun u _ =>
      .linear (show (Fin k → Raw n S) →ₗ[ℝ] ℝ from
       {toFun := fun x => x i j u, map_add' := by intros; rfl, map_smul' := by intros; rfl})
  refine ⟨_,hp,⟨1,by simp [f]⟩,fun x hx => ?_⟩
  simp only [f,prod_ne_zero_iff,mem_univ,forall_const] at hx
  exact hx

theorem ample (C : Submodule ℝ (Cell n S → ℝ)) (m : ℕ)
    (h : ∀ j < m, j * (Fintype.card (Coord p S) + 1) < Fintype.card (Cell n S))
    (hj : k + Fintype.card (Coord p S) ≤ m) (hs : k + finrank ℝ C ≤ m) :
    ∃ x : Fin k → Raw n S, (∀ i, Nonvanishing (x i)) ∧
      Function.Injective (assemble (reduced p) x) ∧
      C ⊓ (assemble (reduced p) x).range = ⊥ := by
  have nc (j) (hj : j < m) := no_fixed p (h j hj)
  have hd : finrank ℝ (TangentData p S) = 1 + Fintype.card (Coord p S) := by
    simp [TangentData,finrank_prod]
  have ha := independent (reduced (S:=S) p) (rpoly p) (single_injective p) nc
    (n:=k) (by omega)
  exact (general_nonzero.and (ha.and (avoid C (rpoly p) nc hs))).some

end Growth
end RankCompetition.TR05.Group
