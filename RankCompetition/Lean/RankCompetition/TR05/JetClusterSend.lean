module

public import RankCompetition.TR05.JetClusterView
public import RankCompetition.TR05.JetClusterRoute

/-!
A first difference gives every cross column. A second difference extracts the shifts within one cluster.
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
namespace Plan
variable {D : Plan I T} {e : T → ℝ} {M : ℝ → Bands I A B}
    {u v w : Grid A B} {j : T}

theorem constant (h : ∀ t, D.patch e j t u v ∈ M t) :
    Pi.single (D.src j) u ∈ special M := by
  have he : IsPoly (fun x : ℝ => x) := IsPoly.linear LinearMap.id
  refine ⟨fun t => D.patch e j t u v,?_,by simp [patch],fun t _ => h t⟩
  exact ((PMap.const _).add (PMap.smul he (PMap.const _))).add
    (PMap.smul (he.pow _) (PMap.const _))

theorem within (h : ∀ t, D.patch e j t u v ∈ M t) (h' : ∀ t, D.patch e j t u w ∈ M t) :
    Pi.single (D.finalRow j) (v-w) ∈ special M := by
  apply constant_in
  intro t ht
  have hx := (M t).sub_mem (h t) (h' t)
  simp only [patch,add_sub_add_left_eq_sub,← smul_sub] at hx
  have he := (M t).smul_mem ((t^2)⁻¹) hx
  rw [inv_smul_smul₀ (pow_ne_zero 2 ht)] at he
  exact (show (Pi.single (D.finalRow j) (v-w) : I → Grid A B) =
      Pi.single (D.finalRow j) v - Pi.single (D.finalRow j) w from
    map_sub (LinearMap.single ℝ (fun _ : I => Grid A B) _) _ _).symm ▸ he

theorem between {k : T} (he : D.src j=D.src k) (hjk : e j≠e k)
    (h : ∀ t, D.patch e j t u v ∈ M t) (g : ∀ t, D.patch e k t u w ∈ M t) :
    Pi.single (D.f (D.src j)) u ∈ special M := by
  have hx : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  let z : I → Grid A B := Pi.single (D.finalRow j) v - Pi.single (D.finalRow k) w
  let a := (Pi.single (D.f (D.src j)) u : I → Grid A B)
  apply ((special M).smul_mem_iff (sub_ne_zero.mpr hjk)).mp
  refine ⟨fun t => (e j-e k) • a + t • z,
    (PMap.const _).add (PMap.smul hx (PMap.const _)),by simp [a],fun t ht => ?_⟩
  have hu := (M t).sub_mem (h t) (g t)
  have hh : D.patch e j t u v - D.patch e k t u w = t • ((e j-e k) • a + t • z) := by
    simp only [patch,mid,z,a,← he,smul_add,smul_sub,sub_smul,pow_two,mul_smul]
    abel
  rw [hh] at hu
  exact ((M t).smul_mem_iff ht).mp hu

variable {z : T → Seed A B} {W : ℝ → Bands I A B}

def Carried (D : Plan I T) (e : T → ℝ) (z : T → Seed A B) (W : ℝ → Bands I A B) : Prop :=
  ∀ t i, Offers (W t) (D.n i) (D.send e t i) (z i)
variable (h : D.Carried e z W)
include h

theorem Carried.left (i : T) (k : ℕ) (hk : k < D.n i) (u : A → ℝ) (t : ℝ) :
    D.patch e i t (outer u (dy (z i) k)) (Layout.lag (fun l => outer u (dy (z i) l)) k) ∈ W t := by
  rw [← sent_x]
  exact (h t i).left _ _ hk

theorem Carried.right (i : T) (k : ℕ) (hk : k < D.n i) (v : B → ℝ) (t : ℝ) :
    D.patch e i t (outer (dx (z i) k) v) (Layout.lag (fun l => outer (dx (z i) l) v) k) ∈ W t := by
  rw [← sent_y]
  exact (h t i).right _ _ hk

theorem Carried.visible (he' : Function.Injective e) (j : I) :
    D.View j z ((special W).comap (LinearMap.single ℝ (fun _ : I => Grid A B) j)) := by
  constructor
  · exact fun i k hk => constant_in W (fun t _ => (h t i).dir j k hk)
  · rintro i rfl k hk v
    exact constant (h.right i k hk v)
  · rintro i rfl k hk u
    exact constant (h.left i k hk u)
  · rintro s t rfl ht ne p hp q hq
    exact between (D.f.injective ht.symm) (he'.ne ne)
      (h.right s p hp (dy (z t) q)) (h.left t q hq (dx (z s) p))
  · rintro i rfl k l hk hl
    have he := within (h.left i (l+1) hl (dx (z i) (k+1))) (h.right i (k+1) hk (dy (z i) (l+1)))
    simp only [Layout.lag,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at he
    exact he

theorem Carried.sum_le [Fintype I] [Fintype A] [Fintype B] (he : Function.Injective e) :
    ∑ j, finrank ℝ (D.least j z) ≤ finrank ℝ (special W) :=
  separate_rows (fun j => D.least j z) _ (fun j _ hx => hx _ (h.visible he j))

end Plan

end Cluster

end RankCompetition.TR05.Jet
