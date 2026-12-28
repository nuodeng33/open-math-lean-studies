module

public import StructureCompetition.BinaryForms.CommonSite

/-! Reflection in a supported axis fixes the entire balanced form. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ} {b x : ℝ}

def reflectSite (b x : ℝ) := if x=b+π then x else b+π+b-x

theorem reflect_top (b : ℝ) : reflectSite b (b+π)=b+π := by simp [reflectSite]

theorem reflect_open (h : x∈Ioo b (b+π)) :
    reflectSite b x=b+π+b-x ∧ reflectSite b x∈Ioo b (b+π) := by
  rw [reflectSite,ite_eq_right h.2.ne]
  exact ⟨rfl,by linarith only [h.2],by linarith only [h.1]⟩

theorem reflect_closed (h : x∈Ioc b (b+π)) : reflectSite b x∈Ioc b (b+π) := by
  rcases h.2.eq_or_lt with rfl|ht
  · rwa [reflect_top]
  exact Ioo_subset_Ioc_self (reflect_open ⟨h.1,ht⟩).2

theorem reflect_twice (h : x∈Ioc b (b+π)) : reflectSite b (reflectSite b x)=x := by
  rcases h.2.eq_or_lt with rfl|ht
  · rw [reflect_top,reflect_top]
  obtain ⟨he,hv⟩ := reflect_open (show x∈Ioo b (b+π) from ⟨h.1,ht⟩)
  rw [(reflect_open hv).1,he]
  ring

theorem reflect_axis (h : x∈Ioc b (b+π)) (d : ℕ) (P : ℝ[X]) (t : ℝ) :
    traceForm d P (2*(b+π)-reflectSite b x)*cos (t-reflectSite b x)^d =
      traceForm d P x * cos (2*(b+π)-t-x)^d := by
  rcases h.2.eq_or_lt with rfl|ht
  · rw [reflect_top,show 2*(b+π)-(b+π)=b+π by ring,
      show 2*(b+π)-t-(b+π)= -(t-(b+π)) by ring,cos_neg]
  rw [(reflect_open (show x∈Ioo b (b+π) from ⟨h.1,ht⟩)).1,
    show 2*(b+π)-(b+π+b-x)=x+π by ring,antipodal,
    show 2*(b+π)-t-x= -(t-(b+π+b-x))+π by ring,cos_add_pi,cos_neg,
    ←neg_one_mul (cos _),mul_pow]
  ring

def mirrored (d : ℕ) (P : ℝ[X]) (b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) :=
  mixture d (S.image (reflectSite b))
    (fun t => w (reflectSite b t)*traceForm d P (2*(b+π)-t))

theorem Lift.mirror_value (h : Lift d P b S w) (t : ℝ) :
    traceForm d (mirrored d P b S w) t=traceForm d P (2*(b+π)-t) := by
  have hi : Set.InjOn (reflectSite b) (S : Set ℝ) := by
    intro x hx y hy he
    rw [←reflect_twice (h.loc _ hx),he,reflect_twice (h.loc _ hy)]
  conv_rhs => rw [h.repr,mixture_value]
  rw [mirrored,mixture_value,Finset.sum_image hi]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [reflect_twice (h.loc _ hx),mul_assoc,reflect_axis (h.loc _ hx),mul_assoc]

theorem Lift.mirror (h : Lift d P b S w) (ht : b+π∈S) :
    Lift d (mirrored d P b S w) b (S.image (reflectSite b)) (w ∘ reflectSite b) := by
  have ha (s) (hs : s∈S) : Active d (mirrored d P b S w) (reflectSite b s) := by
    rw [Active,h.mirror_value]
    have hl := h.loc _ hs
    rcases hl.2.eq_or_lt with rfl|he
    · rw [reflect_top,show 2*(b+π)-(b+π)=b+π by ring]
      exact h.sign _ ht
    rw [(reflect_open (show s∈Ioo b (b+π) from ⟨hl.1,he⟩)).1,
      show 2*(b+π)-(b+π+b-s)=s+π by ring,antipodal,abs_mul,abs_pow,
      abs_neg,abs_one,one_pow,one_mul]
    exact h.sign _ hs
  refine ⟨le_antisymm ?_ ((show |traceForm _ _ _|=1 from ha _ ht).symm.trans_le
    (trace_le _ _ _)),?_,?_,?_,?_⟩
  · refine (spectral_le_iff _ _ _).mpr (fun t => ?_)
    rw [h.mirror_value]
    exact (trace_le _ _ _).trans h.unit.le
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    exact reflect_closed (h.loc t ht)
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    exact ha t ht
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    rw [Function.comp_apply,reflect_twice (h.loc t ht)]
    exact h.pos _ ht
  simp only [h.mirror_value,Function.comp_apply]
  rfl

end
end StructureCompetition.BinaryForms
