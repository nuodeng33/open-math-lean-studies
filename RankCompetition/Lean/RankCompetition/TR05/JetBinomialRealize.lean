module

public import RankCompetition.TR05.JetBinomialChart
public import RankCompetition.TR05.JetCopiesPair

/-!
Realize each binomial certificate in an arbitrary ambient subformat with its specified pivot.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
namespace RankCompetition.TR05.Jet.Binomial

open Radix
variable {d a h k b t p B M : ℕ} {m : Fin a → ℕ} {π : Fin h → Fin a}
variable {w : Fin h → ℕ} {rows : List (List (Fin h))}
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

variable {n : Fin d → ℕ} {S : Finset (Fin d)} (p₀ : Full n)

theorem biject (hb : balanced m π = true) (f : Fin a ≃ S)
    (hn : ∀ i, m i = n (f i)) :
    ∃ e : Fin h ≃ Coord p₀ S, ∀ j, (e j).1 = f (π j) := by
  let g (j : Fin h) := f (π j)
  have he (i : S) : Fintype.card {j // g j = i} = Fintype.card {j : Fin (n i) // j ≠ p₀ i} := by
    obtain ⟨u,rfl⟩ := f.surjective i
    have hl := List.all_eq_true.mp hb u (List.mem_finRange _)
    rw [beq_iff_eq,hn] at hl
    simp only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
    rw [Fintype.card_subtype,← List.toFinset_finRange h,
      List.filter_toFinset,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    simpa only [g,Equiv.apply_eq_iff_eq] using hl
  exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    (Equiv.sigmaCongrRight fun i => Fintype.equivOfCardEq (he i)),fun _ => rfl⟩

theorem produce (hm : Certified m t) (f : Fin a ≃ S)
    (hn : ∀ i, m i = n (f i)) (ht : 2≤t) : Replicate.ExistsAt p₀ S t 1 := by
  obtain ⟨l,π,w,rows,hb,hr,hc⟩ := hm
  obtain ⟨e,he⟩ := biject p₀ hb f hn
  refine ⟨Unit,inferInstance,fun _ => t,fun _ => (show 0<t by omega),by simp,by simp,by simpa using
    (show 1<t by omega),one_block (chart p₀ S) e w hc ?_⟩
  intro s hs
  apply Radix.cell
  intro u hu v hv H
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
  exact congrArg e (List.inj_on_of_nodup_map (hr _ hs) (List.mem_toFinset.mp hi)
    (List.mem_toFinset.mp hj) (f.injective (by rw [← he,← he];exact H)))

open Plane
def three (B : Three S) : Fin 3 ≃ S where
  toFun := ![B.z,B.x,B.y]
  invFun i := if i=B.z then 0 else if i=B.x then 1 else 2
  left_inv i := by
    fin_cases i <;> simp [B.xz,B.yz,B.xy.symm]
  right_inv i := by
    have hh := mem_univ i
    rw [B.all,mem_insert,mem_insert,mem_singleton] at hh
    rcases hh with h|h|h <;> rw [h] <;> simp [B.xz,B.yz,B.xy.symm]

theorem triple (B : Three S) (ht : 2≤t)
    (hm : Certified ![n B.z,n B.x,n B.y] t) :
    Replicate.ExistsAt p₀ S t 1 := by
  refine produce p₀ hm (three B) ?_ ht
  intro i
  fin_cases i <;> rfl

end RankCompetition.TR05.Jet.Binomial
