module

public import RankCompetition.TR05.GrowthRaw

/-!
Permutation of entries between fibers and the dimension bound rule
out a nonzero vector present in every generic span.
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


def changeBase (a b : Cell n S) : Raw n S →ₗ[ℝ] Raw n S where
  toFun x i t := x i (Equiv.swap (a i) (b i) t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def changeCell (a b q : Cell n S) : Cell n S :=
  fun i => Equiv.swap (a i) (b i) (q i)

def changeVal (a b : Cell n S) : (Cell n S → ℝ) →ₗ[ℝ] (Cell n S → ℝ) where
  toFun v q := v (changeCell a b q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem change_mem {v : Cell n S → ℝ} (hv : v ∈ common law k)
    (a b : Cell n S) : changeVal a b v ∈ common law k := by
  refine stable (changeBase a b) ?_ _ ?_ hv
  · intro x;ext i j;simp [changeBase]
  · intro x z
    exact ⟨(z.1,changeBase a b z.2),rfl⟩

theorem full {v : Cell n S → ℝ} (hv : v ∈ common law k) (hn : v ≠ 0) :
    ∀ a : Cell n S, Pi.single a (1:ℝ) ∈ common law k := by
  obtain ⟨q,hq⟩ : ∃ q, v q ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  have ht := project hv q univ
  intro a
  have he : Pi.single a (1:ℝ) =
      (v q)⁻¹ • changeVal q a (fun u : Cell n S =>
        if ∀ i ∈ univ, u i = q i then v u else 0) := by
    ext j
    have e : (∀ i ∈ (univ : Finset S), changeCell q a j i = q i) ↔ j = a := by
      constructor
      · intro h
        funext i
        have hh := congrArg (Equiv.swap (q i) (a i)) (h i (mem_univ i))
        simpa [changeCell] using hh
      · rintro rfl i _
        simp [changeCell]
    by_cases h : j = a
    · subst j
      have ea : changeCell q a a = q := funext fun i => by simp [changeCell]
      simp [changeVal,ea,hq]
    · simp only [changeVal,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,
        e,ite_eq_right h,smul_eq_mul,mul_zero,Pi.single_eq_of_ne h]
  rw [he]
  exact Submodule.smul_mem _ _ (change_mem ht _ _)

variable (p : Full n)

abbrev TangentData (p : Full n) (S : Finset (Fin d)) := ℝ × (Coord p S → ℝ)

def reduced (x : Raw n S) : TangentData p S →ₗ[ℝ] (Cell n S → ℝ) where
  toFun z q := prodCell x q * (z.1 + ∑ i : S, if h : q i = p i then 0 else z.2 ⟨i,q i,h⟩)
  map_add' z w := by
    ext q
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    rw [← mul_add,add_add_add_comm]
    congr 2
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    split <;> simp
  map_smul' c z := by
    ext q
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [mul_left_comm c,mul_add c,mul_sum]
    congr 2
    refine sum_congr rfl ?_
    intro i _
    split <;> simp

theorem law_le (x : Fin k → Raw n S) :
    (assemble law x).range ≤ (assemble (reduced p) x).range := by
  rintro _ ⟨u,rfl⟩
  let z (i : Fin k) : TangentData p S :=
    ((u i).1 + ∑ j, (u i).2 j (p j),
      fun t => (u i).2 t.1 t.2.val - (u i).2 t.1 (p t.1))
  refine ⟨z,?_⟩
  rw [assemble_apply,assemble_apply]
  refine sum_congr rfl ?_
  intro i _
  ext q
  simp only [reduced,law,z,LinearMap.coe_mk,AddHom.coe_mk]
  rw [add_assoc,← sum_add_distrib]
  congr 2
  refine sum_congr rfl ?_
  intro j _
  split
  · next h => simp [h]
  · abel

theorem no_common (h : k * (Fintype.card (Coord p S) + 1) < Fintype.card (Cell n S)) :
    NoCommon (law (n:=n) (S:=S)) k := by
  intro v hv
  change v ∈ common law k at hv
  by_contra hn
  refine common_small (law (n:=n) (S:=S)) (n:=k) ?_ ?_
  case refine_2 =>
    intro q
    have e : (fun a b : Cell n S => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Cell n S)) := Subsingleton.elim _ _
    rw [e]
    exact full hv hn q
  intro x
  have hd := (assemble (reduced p) x).finrank_range_le
  rw [finrank_pi_fintype] at hd
  simp only [TangentData,finrank_prod,Module.finrank_self,finrank_pi,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hd
  exact lt_of_le_of_lt ((Submodule.finrank_mono (law_le p x)).trans hd)
    (by simpa [add_comm] using h)

end Growth
end RankCompetition.TR05.Group
