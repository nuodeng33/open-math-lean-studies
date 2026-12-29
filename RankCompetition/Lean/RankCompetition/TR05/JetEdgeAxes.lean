import RankCompetition.TR05.JetEdgeMain
import RankCompetition.TR05.JetClusterProjective
import RankCompetition.TR05.JetBinaryEdge

/-!
Lift the projective triangle on three factors to arbitrary order.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Edge

theorem three_card (B : Three S) : S.card=3 := by
  have := congrArg Finset.card B.all
  simpa [B.xy,B.xz,B.yz] using this

theorem single_binary (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (B : Three S)
    (he : n B.z+1=n B.x+n B.y) (hu : (∑ i∈Sᶜ, (n i-1)) = 1) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hs : Sᶜ.card ≤ 1 := by
    have h := sum_le_sum (s:=Sᶜ) (f:=fun _ => 1) (g:=fun j => n j-1)
      (fun i _ => by have := hn i;omega)
    simpa [hu] using h
  have hs' : Sᶜ.card ≠ 0 := by intro h;rw [card_eq_zero.mp h,sum_empty] at hu;omega
  obtain ⟨i,hi⟩ := card_eq_one.mp (show Sᶜ.card=1 by omega)
  have hn' : n i=2 := by rw [hi,sum_singleton] at hu;omega
  have h₀ : i ∉ S := mem_compl.mp (by rw [hi];simp)
  have hx (j : S) : j.val≠i := fun e => h₀ (e ▸ j.property)
  apply binary_edge hn hr hg B.x B.y B.z i
    (fun e => B.xy (Subtype.ext e)) (fun e => B.xz (Subtype.ext e)) (hx B.x)
    (fun e => B.yz (Subtype.ext e)) (hx B.y) (hx B.z) _ hn' he
  intro j
  by_cases hj : j ∈ S
  · have ht := mem_univ (⟨j,hj⟩ : S)
    simp only [B.all,mem_insert,mem_singleton,Subtype.ext_iff] at ht
    exact ht.imp_right (Or.imp_right Or.inl)
  have : j∈Sᶜ := mem_compl.mpr hj
  rw [hi,mem_singleton] at this
  exact .inr (.inr (.inr this))

theorem triangle (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (B : Three S) (hz : ∀ i,n i≤n B.z)
    (hc : n B.z+1 ≤ n B.x+n B.y) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  rcases hc.eq_or_lt with he|he
  · let u := ∑ j∈Sᶜ, (n j-1)
    rcases (show u=0 ∨ u=1 ∨ 2≤u by omega) with h|h|h
    · have hs : S=univ := by
        ext j
        simp only [mem_univ,iff_true]
        by_contra hj
        have hv : n j-1 ≤ u :=
          single_le_sum (f:=fun k => n k-1) (fun _ _ => Nat.zero_le _) (mem_compl.mpr hj)
        have := hn j;omega
      subst S
      have hd' := three_card B
      rw [card_univ,Fintype.card_fin] at hd'
      subst d
      rcases le_total (n B.x) (n B.y) with hl|hl
      · exact projective_frontier hn hr hg B hl he
      exact projective_frontier hn hr hg (MaxAxis.flip12 B) hl (he.trans (Nat.add_comm _ _))
    · exact single_binary hn hr hg B he h
    have := (dimensions hn B (u:=u) rfl).2.2
    exact below_half hd hn hr hg B.z hz (by omega)
  exact long_or_triangle hd hn hr hg B hz (by omega)
end Edge

/-- Any three distinct factors may be used, provided the largest is
among them. Equality of projective dimensions is included. -/
theorem projective_axes (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (x y z : Fin d) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hz : ∀ i, n i ≤ n z) (hw : n z+1 ≤ n x+n y) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let A : Finset (Fin d) := {x,y,z}
  let B : Three A := ⟨⟨x,by simp [A]⟩,⟨y,by simp [A]⟩,⟨z,by simp [A]⟩,
    fun he => xy (congrArg Subtype.val he),fun he => xz (congrArg Subtype.val he),
    fun he => yz (congrArg Subtype.val he),by
      ext j
      simp only [mem_univ,mem_insert,mem_singleton,Subtype.ext_iff,true_iff]
      exact (show j.val = x ∨ j.val = y ∨ j.val = z from
        by simpa only [A,mem_insert,mem_singleton] using j.property)⟩
  exact Edge.triangle hd hn hr hg B hz hw

end RankCompetition.TR05.Jet
