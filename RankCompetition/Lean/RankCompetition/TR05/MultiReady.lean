module

public import RankCompetition.TR05.MultiApart
public import RankCompetition.TR05.MultiSelect

/-!
Row-by-row independence and simultaneous choice of the residual points.
Two rows include the common base tangent and one quadratic term. All
other rows need only the two columns from the distinguished line.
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


variable {J : Type} [DecidableEq J] {H : Labels I} {P : Plan I J}

def Bound (H : Labels I) (P : Plan I J) (k : ℕ) : Prop :=
  ∀ j, (P.row H j).card + (if j = P.a ∨ j = P.b then 1 else 0) ≤ k

def RowTest (C : Chart K Q) (H : Labels I) (P : Plan I J) (j : J) (x : I → K → ℝ) :=
  if j = P.a ∨ j = P.b then
    Clear C (C.main 0 1) (P.row H j) (H.s \ P.row H j) x
  else Clear C (C.two 0 1) (P.row H j) (H.s \ P.row H j) x

theorem update_clear (C : Chart K Q) (H : Labels I) {A : Finset I} (ha : A ⊆ H.s)
    (B : D →ₗ[ℝ] (Q → ℝ)) {x y : I → K → ℝ}
    (he : ∀ i ∈ H.s, y i = x i) (h : Clear C B A (H.s \ A) x) :
    Clear C B A (H.s \ A) y := by
  have hxy : family C A y = family C A x := by
    apply LinearMap.ext
    intro z
    change (∑ i : A, tang C (y i) (z i)) = (∑ i : A, tang C (x i) (z i))
    exact sum_congr rfl fun i _ => by rw [he _ (ha i.property)]
  unfold Clear
  rw [hxy]
  exact Apart.congr h (fun i hi => by simp [he _ (mem_sdiff.mp hi).1])

variable {k : ℕ} (p : Full n) (H : Labels I) (P : Plan I J)

theorem one_row (hn : ∀ i, 2 ≤ n i) (ht : 2 ≤ S.card)
    (hk : Bound H P k)
    (hs : (k + Fintype.card (Coord p S)) * (Fintype.card (Coord p S) + 1) <
      Fintype.card (Cell n S))
    (hm : 2 + H.s.card + k * Fintype.card (Coord p S) ≤ Fintype.card (Cell n S))
    (j : J) : General (RowTest (chart p S) H P j) := by
  let L := P.row H j
  let C := chart p S
  let l := Fintype.card (Coord p S)
  let m := k+l+1
  have h₀ (i : ℕ) (hi : i < m) :
      i * (Fintype.card (Coord p S) + 1) < Fintype.card (Cell n S) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hi)) hs
  have hcard : (H.s \ L).card = H.s.card - L.card := card_sdiff_of_subset (P.subset H j)
  have hsub : L.card ≤ H.s.card := card_le_card (P.subset H j)
  have hdis : Disjoint L (H.s \ L) := by
    exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have hc : L.card + (if j = P.a ∨ j = P.b then 1 else 0) ≤ k := hk j
  have hl : 0 < l := by
    let _ := has_coord p S hn (card_pos.mp (by omega))
    exact Fintype.card_pos
  unfold RowTest
  by_cases e : j = P.a ∨ j = P.b
  · simp only [e,ite_true] at hc ⊢
    obtain ⟨q,hq⟩ := quadratic p S hn ht
    have hB : Function.Injective (C.main 0 1) := C.main_inj hq
    apply general_clear C _ hdis
    · refine joint_injective p L _ hB m h₀ (by unfold m l;omega) ?_
      simp only [finrank_prod,finrank_pi,Module.finrank_self,m,l]
      omega
    · change finrank ℝ (ℝ × (Coord p S → ℝ) × ℝ) + L.card *
        (Fintype.card (Coord p S) + 1) + (H.s \ L).card ≤ _
      simp only [finrank_prod,finrank_pi,Module.finrank_self,hcard,Nat.mul_add,Nat.mul_one]
      have ht' := Nat.mul_le_mul_right (Fintype.card (Coord p S)) hc
      rw [Nat.add_mul,one_mul] at ht'
      omega
  · simp only [e,ite_false,add_zero] at hc ⊢
    obtain ⟨u⟩ := has_coord p S hn (card_pos.mp (by omega))
    have hB : Function.Injective (C.two 0 1) := two_injective C 1 ⟨u,one_ne_zero⟩
    apply general_clear C _ hdis
    · refine joint_injective p L _ hB m h₀ (by unfold m l;omega) ?_
      simp only [finrank_prod,Module.finrank_self,m]
      omega
    · change finrank ℝ (ℝ × ℝ) + L.card * (Fintype.card (Coord p S) + 1) +
        (H.s \ L).card ≤ _
      simp only [finrank_prod,Module.finrank_self,hcard,Nat.mul_add,Nat.mul_one]
      have ht' := Nat.mul_le_mul_right (Fintype.card (Coord p S)) hc
      omega

theorem residual [Fintype I] [Fintype J]
    (hn : ∀ i, 2 ≤ n i) (ht : 2 ≤ S.card)
    (hk : Bound H P k)
    (hs : (k + Fintype.card (Coord p S)) * (Fintype.card (Coord p S) + 1) <
      Fintype.card (Cell n S))
    (hm : 2 + H.s.card + k * Fintype.card (Coord p S) ≤ Fintype.card (Cell n S)) :
    ∃ x : I → Coord p S → ℝ, x H.b = 0 ∧ x H.a = 1 ∧ ∀ j, RowTest (chart p S) H P j x := by
  obtain ⟨w,hw⟩ := (General.all univ (P:=RowTest (chart p S) H P)
    (fun j _ => one_row p H P hn ht hk hs hm j)).some
  let x := Function.update (Function.update w H.a 1) H.b 0
  have he : ∀ i ∈ H.s, x i = w i := by
    intro i hi
    have ha : i ≠ H.a := ne_of_mem_of_not_mem hi H.ha
    have hb : i ≠ H.b := ne_of_mem_of_not_mem hi H.hb
    simp [x,ha,hb]
  refine ⟨x,by simp [x],by simp [x,H.ne],?_⟩
  intro j
  specialize hw j (mem_univ _)
  unfold RowTest at hw ⊢
  split <;> split at hw <;> first | contradiction | exact update_clear _ H (P.subset H j) _ he hw

end Growth
end RankCompetition.TR05.Group
