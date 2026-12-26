import PrefixSemiThin
import PrefixAlgebraicRank
open Polynomial MvPolynomial Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open MultiplicationBudget.DropUnion MultiplicationBudget.ReverseBounds
namespace MF25.PrefixFreedom
noncomputable section

theorem semi_family_rank {n h : ℕ} {A : Set (Fin n→ℝ)}
    (hA : Semi (fun x=>x∈A)) (hd : dimension A≤h) :
    ∃ c:Finset ℝ, ∀ x∈A, (AlgebraicIndependent.matroid (generated c) ℝ).eRk (range x)≤h := by
  classical
  let E := Fin (h+1) ↪ Fin n
  let proj : E→((Fin n→ℝ)→ₗ[ℝ](Fin (h+1)→ℝ)) := fun e=>
    { toFun:=fun x i=>x (e i)
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
  have hp (e:E) : ∃ p:MvPolynomial (Fin (h+1)) ℝ,p≠0 ∧ ∀ x∈A, MvPolynomial.eval (x∘e) p=0 := by
    have hs : Semi (fun y=>y∈proj e '' A) := semi_image hA (PMap.linear (proj e))
    have ht : interior (proj e '' A)=∅ := by
      by_contra hn
      have hshow : ShowsDim A (h+1) := ⟨proj e,Set.ne_empty_iff_nonempty.mp hn⟩
      have := hshow.le.trans hd
      omega
    obtain ⟨p,hp,hzero⟩ := thin_real_polynomial hs ht
    exact ⟨p,hp,fun x hx=>hzero (x∘e) ⟨x,hx,rfl⟩⟩
  choose p hp0 hpzero using hp
  let c : Finset ℝ := Finset.univ.biUnion (fun e:E=>(p e).coeffs)
  refine ⟨c,?_⟩
  intro x hx
  let F := generated c
  let M := AlgebraicIndependent.matroid F ℝ
  have dep (e:E) : ¬ AlgebraicIndependent F (x∘e) := by
    intro hi
    have hcoef : ((p e).coeffs:Set ℝ)⊆Set.range (algebraMap F ℝ) := by
      intro a ha
      have hac:a∈c := Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,ha⟩
      exact ⟨⟨a,in_generated hac⟩,rfl⟩
    obtain ⟨q,hq⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hcoef
    have hz : MvPolynomial.aeval (x∘e) q=0 := by
      change MvPolynomial.eval₂ (algebraMap F ℝ) (x∘e) q=0
      rw [MvPolynomial.eval₂_eq_eval_map,hq]
      exact hpzero e x hx
    have hq0 : q=0 := (algebraicIndependent_iff_injective_aeval.mp hi) (hz.trans (map_zero _).symm)
    apply hp0 e
    rw [←hq,hq0,map_zero]
  by_contra hn
  change ¬ M.eRk (range x)≤(h:ℕ∞) at hn
  obtain ⟨I,hI⟩ := M.exists_isBasis (range x) (by simp [M])
  have hcard : (h:ℕ∞)<I.encard := by rw [hI.encard_eq_eRk];exact lt_of_not_ge hn
  have hfin : I.Finite := (Set.finite_range x).subset hI.subset
  let _ : Fintype I := hfin.fintype
  have hc : h+1≤Fintype.card I := by
    rw [← Set.coe_fintypeCard I] at hcard
    exact Nat.succ_le_of_lt (by exact_mod_cast hcard)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hc : Fintype.card (Fin (h+1))≤Fintype.card I)
  have hpre (i:I) : ∃ k:Fin n,x k=(i:ℝ) := hI.subset i.property
  choose g hg using hpre
  have hgi : Function.Injective g := by intro a b hab;apply Subtype.ext;rw [←hg a,←hg b,hab]
  let e : E := j.trans (⟨g,hgi⟩ : I↪Fin n)
  have hi : AlgebraicIndependent F ((↑):I→ℝ) := AlgebraicIndependent.matroid_indep_iff.mp hI.indep
  apply dep e
  have hh : x∘e=((↑):I→ℝ)∘j := by funext i;exact hg (j i)
  rw [hh]
  exact hi.comp j j.injective
#print axioms semi_family_rank
end
end MF25.PrefixFreedom
