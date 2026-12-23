module

public import StructureCompetition.BinaryForms.RatioBranches

/-! Coincidence of two continuous lifts propagates on any connected parameter set. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {H : ℂ[X]} {q : ℂ} {A B : ℂ → ℂ}

theorem disk_preconnected : IsPreconnected unitDisk :=
  (convex_ball (0:ℂ) 1).isPreconnected

theorem DiskData.agreement (h : DiskData d H)
    {X : Type*} [TopologicalSpace X] {S : Set X} (hs : IsPreconnected S)
    {w u v : X → ℂ} (hw : ContinuousOn w S) (hu : ContinuousOn u S)
    (hv : ContinuousOn v S)
    (hi : ∀ x∈S, (diskCritical d H).eval (w x*u x)≠0)
    (he : ∀ x∈S, ratioEquation d H (w x) (u x)=0)
    (hf : ∀ x∈S, ratioEquation d H (w x) (v x)=0)
    {x : X} (hx : x∈S) (hx' : u x=v x) : EqOn u v S := by
  have hh (y) (hy : y∈S) : ∀ᶠ z in 𝓝[S] y, u y=v y ↔ u z=v z := by
    by_cases hz : u y=v y
    · obtain ⟨T,hT⟩ := BinaryForms.local_ratio h.positive (he _ hy)
        (hi y hy)
      have hg : Tendsto v (𝓝[S] y) (𝓝 (u y)) := hz.symm ▸ hv y hy
      filter_upwards [hT.matches (hw y hy) (hu y hy) (eventually_mem_nhdsWithin.mono
          (fun z h => he z h)),
        hT.matches (hw y hy) hg (eventually_mem_nhdsWithin.mono
          (fun z h => hf z h))] with z h₁ h₂
      exact iff_of_true hz (h₁.symm.trans h₂)
    have hn := (hu y hy).sub (hv y hy)
    filter_upwards [hn.eventually_ne (sub_ne_zero.mpr hz)] with z hh
    exact iff_of_false hz (sub_ne_zero.mp hh)
  intro y hy
  exact (hs.induction₂ (fun a b => (u a=v a ↔ u b=v b)) hh
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hx hy).mp hx'

theorem RatioBranch.unique (h : RatioBranch d H A) (g : RatioBranch d H B)
    (hq : q∈unitDisk) (he : A q=B q) : EqOn A B unitDisk :=
  h.data.agreement disk_preconnected (w := id) continuousOn_id h.cont g.cont
    (fun w hw => h.data.regular _ (mem_disk.mp (h.inside w hw))) h.root g.root hq he

theorem RatioBranch.center (h : RatioBranch d H B) :
    (B 0)^d=H.eval 0 :=
  (ratio_center h.data.positive).mp (h.root _ disk_zero)

theorem RatioBranch.nonzero (h : RatioBranch d H B) (hq : q∈unitDisk) : B q≠0 :=
  h.data.ratio_ne (h.root _ hq)

theorem RatioBranch.reflection (h : RatioBranch d H B) :
    RatioBranch d H (fun q => B (-q)) := by
  have hneg {q : ℂ} (hq : q∈unitDisk) : -q∈unitDisk :=
    mem_disk.mpr (by rw [norm_neg];exact mem_disk.mp hq)
  refine ⟨h.data,h.cont.comp (by fun_prop) (fun _ hx => hneg hx),fun q hq => ?_,fun q hq => ?_⟩
  · have he := h.root _ (hneg hq)
    rw [ratioEquation,neg_mul,h.data.even,←pow_mul,mul_comm d,pow_mul,neg_sq,←pow_mul,
      mul_comm 2,pow_mul] at he
    exact he
  have hi := mem_disk.mp (h.inside _ (hneg hq))
  rw [neg_mul,norm_neg] at hi
  exact mem_disk.mpr hi

theorem RatioBranch.even (h : RatioBranch d H B) (hq : q∈unitDisk) : B (-q)=B q :=
  h.reflection.unique h disk_zero (by simp) hq

end
end StructureCompetition.BinaryForms
