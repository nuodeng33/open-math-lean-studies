module

public import RankCompetition.NR01.TransferScaleFlats

/-! Approximate two vectors constrained to be orthogonal for a
known bilinear form. A possible degeneracy of the second-vector
constraint becomes a linear restriction on the first vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n d : ℕ}

structure Pairing (n d : ℕ) where
  form : Profile d →ₗ[ℝ] Profile d →ₗ[ℝ] ℝ
  known : ∀ x y, Over n x → Over n y → RationalAt n (form x y)
  continuous : Continuous (fun p : Profile d × Profile d => form p.1 p.2)

namespace Pairing

variable (B : Pairing n d) {x y : Profile d} {U V : Flat d}

def flip : Pairing n d :=
  ⟨B.form.flip,(fun x y hx hy => B.known y x hy hx),B.continuous.comp continuous_swap⟩

def perpendicular (V : Flat d) : Flat d where
  carrier := {x | ∀ y ∈ V, B.form x y = 0}
  add_mem' := by
    intro a b ha hb y hy
    rw [map_add,LinearMap.add_apply,ha _ hy,hb _ hy,zero_add]
  zero_mem' := by simp
  smul_mem' := by
    intro a b hb y hy
    rw [map_smul,LinearMap.smul_apply,hb _ hy,smul_zero]

lemma orthogonal (hn : 0 < n) (hu : Good n U) (hv : Good n V) :
    Good n (U ⊓ B.perpendicular V) := by
  apply hu.restrict hn inf_le_left
  intro x hx hh
  have he : ¬∀ y ∈ V, B.form x y = 0 := fun h => hh ⟨hx,h⟩
  push Not at he
  obtain ⟨y,hy,he⟩ := he
  obtain ⟨z,hz,ho,hf⟩ := hv.nonzero hy he
  exact ⟨B.form.flip z,fun a ha => B.known _ _ ha ho,
    fun _ ha => LinearMap.mem_ker.mpr (ha.2 z hz),hf⟩

lemma limit {a b : ℕ → Profile d} (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun i => B.form (a i) (b i)) atTop (𝓝 (B.form x y)) := by
  have hc : Continuous (fun p : Profile d × Profile d => B.form p.1 p.2) :=
    B.continuous
  exact (hc.tendsto (x,y)).comp (ha.prodMk_nhds hb)

def Follows (U V : Flat d) (x y : Profile d) :=
  ∀ a, Approximates n U x a → ∃ b, Approximates n V y b ∧ ∀ m, B.form (a m) (b m) = 0

lemma regular (hn : 0 < n) (hv : Good n V) (hy : y ∈ V)
    (he : B.form x y = 0) (hh : x ∉ B.perpendicular V) :
    B.Follows U V x y := by
  have hs : ¬∀ z ∈ V, B.form x z = 0 := hh
  push Not at hs
  obtain ⟨z,hz,hs⟩ := hs
  obtain ⟨v,hv',ho,hf⟩ := hv.nonzero hz hs
  intro a ha
  obtain ⟨b,hb,ht⟩ := hv y hy
  let w (m : ℕ) := b m - (B.form (a m) (b m) / B.form (a m) v) • v
  let c (m : ℕ) := if B.form (a m) v = 0 then 0 else w m
  have hc (m : ℕ) : c m ∈ V ∧ Over n (c m) ∧ B.form (a m) (c m) = 0 := by
    unfold c
    split
    · exact ⟨V.zero_mem,over_zero _ _,map_zero _⟩
    next h =>
      refine ⟨V.sub_mem (hb m).1 (V.smul_mem _ hv'),(hb m).2.sub
        (ho.scale (rational_div hn (B.known _ _ (ha.1 m).2 (hb m).2)
          (B.known _ _ (ha.1 m).2 ho))),?_⟩
      unfold w
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]
  refine ⟨c,⟨fun m => ⟨(hc m).1,(hc m).2.1⟩,?_⟩,fun m => (hc m).2.2⟩
  have hlim := B.limit ha.2 (tendsto_const_nhds (x := v))
  have hw : Tendsto w atTop (𝓝 y) := by
    have hw' := ht.sub (((B.limit ha.2 ht).div hlim hf).smul (tendsto_const_nhds (x := v)))
    rw [he,zero_div,zero_smul,sub_zero] at hw'
    exact hw'
  exact hw.congr' ((hlim.eventually_ne hf).mono fun m hm =>
    by simp [c,show B.form (a m) v ≠ 0 from hm])

theorem bridge (hn : 0 < n) (hu : Good n U) (hv : Good n V) (hx : x ∈ U)
    (hy : y ∈ V) (he : B.form x y = 0) :
    ∃ W ≤ U, x ∈ W ∧ Good n W ∧ B.Follows W V x y := by
  by_cases hh : x ∈ B.perpendicular V
  · refine ⟨_,inf_le_left,⟨hx,hh⟩,B.orthogonal hn hu hv,?_⟩
    intro a ha
    obtain ⟨b,hb⟩ := hv y hy
    exact ⟨b,hb,fun m => (ha.1 m).1.2 _ (hb.1 m).1⟩
  exact ⟨U,le_rfl,hx,hu,B.regular hn hv hy he hh⟩

end Pairing
end RankCompetition.NR01.Transfer.Scale
