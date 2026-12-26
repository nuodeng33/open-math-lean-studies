module

public import TensorFrontiers.TR19.Hopf.Many.Count

/-! Parity obstruction on a finite product of unit spheres with a separate character for every real coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf.Many

open Borsuk Function

variable {k : ℕ} {n : Fin k → ℕ}

open Set
variable {p : ℕ}

def domain (n : Fin k → ℕ) : Set (Inputs n) := Set.pi Set.univ (fun i => shell (n i))

theorem compact_domain : IsCompact (domain n) :=
  isCompact_univ_pi (fun i => shell_compact (n i))

theorem inhabited_domain (hn : ∀ i, 0 < n i) : (domain n).Nonempty := by
  choose x hx using fun i => shell_nonempty (hn i)
  exact ⟨x,fun i _ => hx i⟩

theorem uniform (hn : ∀ i, 0 < n i) (f : Inputs n → Point p) (hc : Continuous f)
    (h : ∀ x : Inputs n, (∀ i, x i ≠ 0) → f x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ domain n, ∀ v ∈ domain n, dist u v < δ →
      dist (f u) (f v) < ‖f u‖ := by
  obtain ⟨u,hu,hm⟩ := compact_domain.exists_isMinOn (inhabited_domain hn) hc.norm.continuousOn
  have hp := norm_pos_iff.mpr (h u (fun i => shell_ne_zero (hu i trivial)))
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuousOn_iff.mp
    (compact_domain.uniformContinuousOn_of_continuous hc.continuousOn) _ hp
  exact ⟨δ,hδ,fun x hx y hy he => (hc' _ hx _ hy he).trans_le (hm hx)⟩

variable (hn : ∀ i, 0 < n i) (χ : Fin p → Rule k) (f : Inputs n → Point p)

def orientAt (i : Fin k) (x : Inputs n) (r : Rule k) : Bit :=
  @orient (n i) ⟨(hn i).ne'⟩ (r i) (x i)

def label (t : Fin p) : Label n where
  rule := χ t
  test x := scalar (f x t) (∑ i, orientAt hn i x (χ t))

theorem sign_law (h : ∀ i x t, f (flip i x) t = if χ t i then -f x t else f x t)
    (i : Fin k) (t : Fin p) : Law i (label hn χ f t) := by
  intro x hx
  apply scalar_flip _ _ _ _ _ (h i x t)
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single i]
  · simp only [orientAt,flip,↓reduceIte]
    exact @orient_neg (n i) ⟨(hn i).ne'⟩ (χ t i) (x i) (hx i)
  · intro j _ hji
    simp only [orientAt,flip,ite_eq_right hji,twice]
  simp

theorem zero_property (k : ℕ) : ZeroProperty k := by
  intro n p hn χ _ ho f hc hflip
  by_contra! h
  have np : NeZero p := by
    constructor
    intro he
    obtain ⟨x,hx⟩ := inhabited_domain hn
    exact h x (fun i => shell_ne_zero (hx i trivial))
      (by funext i; have hi := i.isLt; omega)
  obtain ⟨δ,hδ,hu⟩ := uniform hn f hc h
  choose scale hs using fun i => fine_scale (n i) hδ
  let P : Families n := fun i => refinedFamily (n i) (scale i)
  let ms := List.ofFn (label hn χ f)
  refine obstruction P (ms:=ms) (e:=fun i => n i - 1) ?_ ?_ ?_ ?_
  · intro i m hm
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hm
    exact sign_law hn χ f hflip i t
  · intro i
    change n i - 1 < n i
    exact Nat.sub_lt (hn i) Nat.one_pos
  · simpa [ms,List.map_ofFn,Function.comp_def,label] using ho
  intro C hC
  have hn' (i) : C i ≠ [] := fun he => by
    have hl := (hC i).1
    rw [he,List.length_nil] at hl
    omega
  choose u hm using (fun i => List.exists_mem_of_ne_nil (C i) (hn' i))
  have hd (i) : Mesh (shell (n i)) (rate (n i) ^ scale i * 2) (C i) := (hC i).2
  have hu' : u ∈ domain n := fun i _ => (hd i).inside _ (hm i)
  let t := largest (f u)
  refine ⟨label hn χ f t,List.mem_ofFn.mpr ⟨t,rfl⟩,signBit (f u t),?_⟩
  intro v hv
  have hv' : v ∈ domain n := fun i _ => (hd i).inside _ (hv i)
  have he : dist u v < δ := (dist_pi_lt_iff hδ).mpr
    (fun i => ((hd i).diam _ (hm i) _ (hv i)).trans_lt (hs i))
  have hh := (dist_le_pi_dist (f u) (f v) t).trans_lt (hu u hu' v hv' he)
  rw [Real.dist_eq,← largest_norm (f u)] at hh
  exact scalar_near hh

end TensorFrontiers.TR19.Hopf.Many
