module

public import RankCompetition.TR05.JetClusterSplitBatch

/-!
Turn the shifted square cost into a simultaneous block placement.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Split
variable {q h u v z x y : ℕ}

theorem pay (hq : 1 ≤ q) (ha : v ≤ a) (hb : v ≤ b)
    (hh : h+2 = a+b) (hu : u=q ∨ u=q+1) (hv : v=q ∨ v=q+1)
    (ht : 2*q ≤ h) (hr : v ≤ r)
    (h₁ : r+q+(2*q-1)*u+(h-2*q)*v+x ≤ a*b+y)
    (h₂ : 2*u+y ≤ q+z) :
    r-v+u^2+x ≤ (a-v)*(b-v)+z := by
  have h₃ : u^2+q*q+q = (2*q+1)*u := by
    rcases hu with rfl | rfl <;> ring
  have h₄ : (a-v)*(b-v)+v+(h-2*q)*v+q*q+q=a*b := by
    have ha' := congrArg (fun t => t*(b-v)) (Nat.add_sub_of_le ha)
    have hb' := congrArg (fun t => a*t) (Nat.add_sub_of_le hb)
    have hb'' := congrArg (fun t => v*t) (Nat.add_sub_of_le hb)
    have ht' := congrArg (fun t => t*v) (Nat.add_sub_of_le ht)
    have hh' := congrArg (fun t => t*v) hh
    have hv' : v*v+q*q+q=2*q*v+v := by rcases hv with rfl|rfl <;> ring
    nlinarith only [ha',hb',hb'',ht',hh',hv']
  have h₅ : (2*q-1)*u+2*u=(2*q+1)*u := by rw [← add_mul,show 2*q-1+2=2*q+1 by omega]
  omega

open Batches
namespace Blocks
variable [Fintype I] [Nonempty I] (D : Blocks I q)

theorem ready (ha : 2*q+2 ≤ a) (hb : 3*q+2 ≤ b)
    (hd : ∀ i, D.f i ≠ i) (he : ∀ i, D.dst i ≠ i) (ht : ∑ i, D.n i = r)
    (hc : ∀ i, r-D.n (D.dst i)+D.n (D.f i)^2+D.square i ≤
         (a-D.n (D.dst i))*(b-D.n (D.dst i))+D.charge (D.f i)) :
    ∃ (T : Type) (_ : Fintype T) (P : Plan I T), P.Ready a b r := by
  refine Batches.build D.packs D.f hd D.n D.charge (fun i => toRow D.packs i Batch.n)
    (fun i => D.square (D.dst.symm i)) (D.total ht) (D.fewer ht)
    (fun i => ⟨(D.outgoing i).1,(D.outgoing i).2,rfl,(D.inward i).2⟩) ?_ ?_
  · intro i
    have := D.len i
    have := D.len (D.f.symm i)
    have := (D.inward i).1
    refine ⟨by omega,by omega,by omega,?_⟩
    obtain ⟨j,rfl⟩ := D.dst.surjective i
    rw [D.dst.symm_apply_apply,show D.f.symm (D.dst j)=D.f j from D.f.symm_apply_apply _]
    exact hc j
  rintro ⟨i,j⟩ _
  rw [D.source,D.target]
  obtain ⟨h,h'⟩ := D.item i j
  have := D.len i
  have := D.len (D.f i)
  refine ⟨h,by omega,fun _ => ⟨he i,hd (D.f i),?_⟩⟩
  have := D.len (D.f.symm (D.dst i))
  have := D.len (D.dst i)
  omega

end Blocks
end Split

end Cluster

end RankCompetition.TR05.Jet
