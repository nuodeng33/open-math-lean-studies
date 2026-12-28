module

public import LogRank.TagStable

/-! Simultaneous control of all projected minimum fits and allowed probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]
variable {p : Key Z d → ℝ} (M : Marks J p k θ)

variable {z : X → Z → ℝ} {x : X}

theorem score_cont (Z : Type) [Fintype Z] (d s : ℕ) (L θ : ℝ) :
    Continuous (fun q : ℝ × Joint Z d =>
      en (Square.read (Matrix.of q.2.2) (residue L θ q.2.1) s)) := by
  apply cont_en
  apply continuous_pi
  intro y
  have hu (i : Fin s) : Continuous (fun q : ℝ × Joint Z d => (Matrix.of q.2.2).col (y i)) :=
    continuous_pi fun a => (continuous_apply_apply a (y i)).comp
      (continuous_snd.comp continuous_snd)
  exact ((residue_cont Z d L θ).comp (continuous_fst.comp continuous_snd)).dotProduct
    (cont_chain _ hu)

theorem tag_tube (hp : DegreeLE p k) (hd : k+k ≤ d)
    (ht : ∀ H : Op Z d, Moment.Contractive H → (∀ i, H.col i ∈ positive z x) →
      en (Square.read H (residue L θ p) s) < ε^2*(1+Angle.mass H)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (v : Key (Z ⊕ J) d → ℝ) (H : Op (Z ⊕ J) d),
        en v ≤ 1 → Moment.Contractive H →
        (t,v,fun a i => H a i) ∈ stable M L z x →
        en (Square.read H (residue L θ v) s) < ε^2*(1+Angle.mass H) := by
  let V : Set (ℝ × Joint (Z ⊕ J) d) := (stable M L z x)ᶜ ∪
    {q | en (Square.read (Matrix.of q.2.2) (residue L θ q.2.1) s) < ε^2*(1+Angle.mass (Matrix.of q.2.2))}
  have hprice : Continuous (fun q : ℝ × Joint (Z ⊕ J) d =>
      ε^2 * (1 + Angle.mass (Matrix.of q.2.2))) := by
    simp only [Angle.mass_sum,Matrix.of_apply]
    refine continuous_const.mul (continuous_const.add (continuous_finsetSum _ (fun i _ => ?_)))
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply_apply i j).comp (continuous_snd.comp continuous_snd)).pow 2
  have hv : IsOpen V := (stable_closed M L z x).isOpen_compl.union
    (isOpen_lt (score_cont _ _ _ _ _) hprice)
  have hh : ({0} : Set ℝ) ×ˢ boxJoint (Z ⊕ J) d ⊆ V := by
    rintro ⟨t,v,H⟩ ⟨ht',_⟩
    obtain rfl : t = 0 := ht'
    by_cases hu : (0,v,H) ∈ stable M L z x
    · exact Or.inr (stable_limit M hp hd ht (v := v) (H := Matrix.of H) hu)
    exact Or.inl hu
  obtain ⟨U,W,hU,_,hu,hw,h⟩ := generalized_tube_lemma isCompact_singleton
    (compact_joint (Z ⊕ J) d) hv hh
  filter_upwards [hU.mem_nhds (hu (Set.mem_singleton (0:ℝ)))] with t ht'
  intro v H hv' hc ha
  have hy : (t,v,fun a i => H a i) ∈ V := h ⟨ht',hw (joint_mem hv' hc)⟩
  exact hy.resolve_left (fun hh => hh ha)

omit [Fintype Z] in
theorem tag_central {v : Key Z d → ℝ} (hv : v ∈ positive z x) : central v := by
  apply central_of_span
  refine (Submodule.span_le.mpr ?_ : Jet.space z x ≤
    Submodule.span ℝ (Set.range (Jet.eval (Z := Z) (d := d)))) (((mem_positive _ _).mp hv).1)
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨_,rfl⟩

end LogRank.NilTest
