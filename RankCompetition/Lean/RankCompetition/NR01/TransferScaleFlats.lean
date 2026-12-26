module

public import RankCompetition.NR01.TransferScaleRational

/-! Real subspaces defined by homogeneous linear equations over
the coefficient field have dense points over that field. The
equations need only separate the subspace from its complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n d : ℕ}

abbrev Flat (d : ℕ) := Submodule ℝ (Profile d)

def Approximates (n : ℕ) (V : Flat d) (x : Profile d) (y : ℕ → Profile d) :=
  (∀ m, y m ∈ V ∧ Over n (y m)) ∧ Tendsto y atTop (𝓝 x)

def Good (n : ℕ) (V : Flat d) := ∀ x ∈ V, ∃ y, Approximates n V x y

def DefinedForm (n : ℕ) (f : Profile d →ₗ[ℝ] ℝ) :=
  ∀ x, Over n x → RationalAt n (f x)

lemma Good.full (n d : ℕ) : Good n (⊤ : Flat d) := by
  intro x _
  obtain ⟨y,h,ht⟩ := dense_over n x
  exact ⟨y,fun m => ⟨Submodule.mem_top,h m⟩,ht⟩

variable {V W : Flat d} {f : Profile d →ₗ[ℝ] ℝ}

lemma Good.nonzero (h : Good n V) {x : Profile d} (hx : x ∈ V) (hf : f x ≠ 0) :
    ∃ y ∈ V, Over n y ∧ f y ≠ 0 := by
  obtain ⟨y,hy,ht⟩ := h x hx
  have hh : Tendsto (fun m => f (y m)) atTop (𝓝 (f x)) :=
    (f.continuous_of_finiteDimensional.tendsto x).comp ht
  obtain ⟨m,hm⟩ := (hh.eventually_ne hf).exists
  exact ⟨y m,(hy m).1,(hy m).2,hm⟩

lemma Good.cut (h : Good n V) (hn : 0 < n) (hf : DefinedForm n f) :
    Good n (V ⊓ LinearMap.ker f) := by
  intro x hx
  obtain ⟨y,hy,ht⟩ := h x hx.1
  by_cases hs : ∃ z ∈ V, Over n z ∧ f z ≠ 0
  · obtain ⟨z,hz,ho,he⟩ := hs
    let w (m : ℕ) := y m - (f (y m)/f z) • z
    refine ⟨w,fun m => ⟨⟨V.sub_mem (hy m).1 (V.smul_mem _ hz),?_⟩,?_⟩,?_⟩
    · unfold w
      apply LinearMap.mem_ker.mpr
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ he,sub_self]
    · exact (hy m).2.sub (ho.scale (rational_div hn (hf _ (hy m).2) (hf _ ho)))
    have hu : Tendsto (fun m => f (y m)) atTop (𝓝 (f x)) :=
      (f.continuous_of_finiteDimensional.tendsto x).comp ht
    have hx' := LinearMap.mem_ker.mp hx.2
    have hh := ht.sub ((hu.div_const (f z)).smul (tendsto_const_nhds (x := z)))
    rw [hx',zero_div,zero_smul,sub_zero] at hh
    exact hh
  exact ⟨y,fun m => ⟨⟨(hy m).1,LinearMap.mem_ker.mpr
    (not_not.mp fun he => hs ⟨_,(hy m).1,(hy m).2,he⟩)⟩,(hy m).2⟩,ht⟩

lemma Good.restrict (h : Good n V) (hn : 0 < n) (hw : W ≤ V)
    (hs : ∀ x ∈ V, x ∉ W → ∃ f : Profile d →ₗ[ℝ] ℝ,
      DefinedForm n f ∧ W ≤ LinearMap.ker f ∧ f x ≠ 0) : Good n W := by
  suffices hh : ∀ m, ∀ U : Flat d, finrank ℝ U = m → Good n U → W ≤ U → U ≤ V → Good n W from
    hh _ _ rfl h hw le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hu hg hw' hv
    by_cases he : U ≤ W
    · rwa [le_antisymm hw' he]
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp he
    obtain ⟨f,hf,hk,hnx⟩ := hs _ (hv hx) hx'
    have ht : U ⊓ LinearMap.ker f < U :=
      lt_of_le_not_ge inf_le_left (fun hc => hnx (LinearMap.mem_ker.mp (hc hx).2))
    have ht' : finrank ℝ ↥(U ⊓ LinearMap.ker f : Flat d) < finrank ℝ U :=
      lt_of_not_ge fun he => ht.ne (Submodule.eq_of_le_of_finrank_le ht.le he)
    exact ih _ (ht'.trans_eq hu)
      _ rfl (hg.cut hn hf) (le_inf hw' hk) (inf_le_left.trans hv)

end RankCompetition.NR01.Transfer.Scale
