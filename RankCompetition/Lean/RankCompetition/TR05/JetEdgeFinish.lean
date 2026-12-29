import RankCompetition.TR05.JetEdgeOptions
import RankCompetition.TR05.JetEdgePaired
import RankCompetition.TR05.JetCopiesResult
import RankCompetition.TR05.JetTwinResolve

/-!
Use the sorted triple and the remaining factors at the exact ambient rank threshold.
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
open Twin.Test (Axes height prod upper)
open Triangle.Lift (width mass cap)
variable {l : List ℕ} {s a b c u w : ℕ}

variable {T : Finset (Fin d)}

theorem dimensions (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hT : (∑ j∈Sᶜ, (n j-1)) = u) :
    (1+∑ j, (n j-1)) = n B.x+n B.y+n B.z-2+u ∧
    (∏ j, n j) = (∏ j∈Sᶜ, n j)*(n B.x*n B.y*n B.z) ∧
    heightAt n B.z = n B.x+n B.y-2+u := by
  obtain ⟨he,hf⟩ := Triangle.Lift.index_eq hn B
  have hs : (1+∑ j,(n j-1))=n B.x+n B.y+n B.z-2+u := by
    rw [← sum_add_sum_compl S (fun j => n j-1),he,hT]
    have := hn B.x;have := hn B.y;omega
  refine ⟨hs,?_,?_⟩
  · rw [← prod_mul_prod_compl S n,hf,mul_comm]
  rw [← add_sum_erase univ (fun j => n j-1) (mem_univ B.z.val)] at hs
  have := hn B.x
  have := hn B.z
  unfold heightAt
  omega

theorem strict_long (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hz : ∀ i, n i ≤ n B.z)
    (hab : n B.x ≤ n B.y) (hc : n B.x+n B.y-1 ≤ n B.z)
    (hl : n B.z < heightAt n B.z) (hm : ∀ i ∈ Sᶜ, n i ≤ n B.x) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let u := ∑ i∈Sᶜ, (n i-1)
  obtain ⟨hh,hf,hz'⟩ := dimensions hn B (u:=u) rfl
  rw [hz'] at hl
  have hu := ambient (by omega) hn hr hg
  rw [hh,hf] at hu
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  have hall : Sᶜ ∪ S=univ := by ext; simp
  rcases options p hn B disjoint_compl_left rfl hm hab hc hl hu with h|h|⟨l,hx,h⟩
  · rw [hall] at h
    exact Twin.use_reach p (by omega) hn hr hg h
  · exact of_square_bound hd hn hr hg B.z hz (by rw [hh,hf];exact h)
  have ht : u=height l := hx.count.1
  have ht' := hx.count.2.1
  rw [ht,ht'] at hu
  let s := cap (n B.x) (n B.y) (n B.z) l
  have hs : r ≤ s :=
    (Nat.le_div_iff_mul_le (by have := hn B.z;unfold width;omega :
      0 < width (n B.x) (n B.y) (n B.z) l)).mpr hu
  have go (k) (htest : descend (n B.x) (n B.y) (n B.z) k l s=true) :
      InfiniteMean n r ∧ FiniteAngularMean n r := by
    have H := drop_fit p hn B hab hc hx disjoint_compl_left htest
    rw [hall] at H
    exact Twin.use_reach p (by omega) hn hr hg ⟨_,_,hs,H⟩
  rcases h with h|h|h|h
  · apply Twin.transpose_cost hd hn hr hg B.z hz hs
    rw [hz',ht,hf,ht',← mul_assoc (prod l)]
    exact Nat.mul_le_mul_right _ h
  · exact go _ h
  · exact paired_single hd hn hr hg B hx hs h
  exact go _ h

end Edge

end RankCompetition.TR05.Jet
