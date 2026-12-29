module

public import RankCompetition.TR05.JetNodes

/-!
An inverse Vandermonde row cancels every lower-degree contribution to a moving jet.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

variable {q n : ℕ} {α : Fin q → ℝ}
variable {X E : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]

private theorem expand (P : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => X) E) (x y : X) (a : ℝ) :
    P (fun _ => a • x + y) =
    ∑ S : Finset (Fin n), a ^ S.card • P (S.piecewise (fun _ => x) (fun _ => y)) := by
  change P ((fun _ => a • x) + (fun _ => y)) = _
  rw [P.map_add_univ]
  apply sum_congr rfl
  intro S _
  let z : Fin n → X := S.piecewise (fun _ => x) (fun _ => y)
  have he : S.piecewise (fun _ => a • x) (fun _ => y) =
      S.piecewise (fun i => a • z i) z := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi,z]
  rw [he,P.map_piecewise_smul (fun _ => a)]
  simp only [RingHom.id_apply,prod_const]
  rfl

theorem cancel (h : Function.Injective α) (i : Fin q) (hn : n ≤ i.val)
    (P : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => X) E) (x y z : X) :
    ∑ j, weight α i j • P (fun _ => α j • x + y) =
    ∑ j, weight α i j • P (fun _ => α j • x + z) := by
  simp only [expand,Finset.smul_sum,smul_smul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin q))) (t := (univ : Finset (Finset (Fin n))))]
  apply sum_congr rfl
  intro S _
  by_cases hS : S = univ
  · subst S
    have e : (univ : Finset (Fin n)).piecewise (fun _ => x) (fun _ => y) =
        univ.piecewise (fun _ => x) (fun _ => z) := by ext; simp
    rw [e]
  have hs : S.card < n := by
    have hu : S.card ≤ n := by simpa using S.card_le_univ
    exact lt_of_le_of_ne hu (fun e => hS (eq_univ_of_card S (by simpa using e)))
  let k : Fin q := ⟨S.card,by omega⟩
  have hne : i ≠ k := fun he => (show S.card < i.val from lt_of_lt_of_le hs hn).ne
    (congrArg Fin.val he.symm)
  have hw : ∑ j, weight α i j * α j ^ S.card = 0 :=
    (weight_power h i k).trans (ite_eq_right hne)
  simp only [← Finset.sum_smul,hw,zero_smul]

theorem partial_cancel {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : Function.Injective α) (i : Fin q)
    (P : FormalMultilinearSeries ℝ Y Z) (x y z : Y) :
    ∑ j, weight α i j • P.partialSum (i.val+1) (α j • x + y) =
    ∑ j, weight α i j • P.partialSum (i.val+1) (α j • x + z) := by
  simp only [FormalMultilinearSeries.partialSum,Finset.smul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin q))) (t := range (i.val+1))]
  refine sum_congr rfl fun n hn => ?_
  exact cancel h i (Nat.le_of_lt_succ (mem_range.mp hn)) (P n).toMultilinearMap x y z

end RankCompetition.TR05.Jet
