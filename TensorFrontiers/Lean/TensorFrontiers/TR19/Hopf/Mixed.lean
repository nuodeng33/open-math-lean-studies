module

public import TensorFrontiers.TR19.Hopf.Test

/-! A nonzero character coefficient forces a common zero of the scalar constraints on three nonzero vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

open Set

variable {r s t p : ℕ}

def region (r s t : ℕ) : Set (Domain r s t) := shell r ×ˢ shell s ×ˢ shell t

theorem region_compact (r s t : ℕ) : IsCompact (region r s t) :=
  (shell_compact r).prod ((shell_compact s).prod (shell_compact t))

theorem region_nonempty (hr : 0<r) (hs : 0<s) (ht : 0<t) :
    (region r s t).Nonempty := by
  obtain ⟨x,hx⟩ := shell_nonempty hr
  obtain ⟨y,hy⟩ := shell_nonempty hs
  obtain ⟨z,hz⟩ := shell_nonempty ht
  exact ⟨(x,y,z),hx,hy,hz⟩

namespace Test

variable (T : Test r s t p)

def output (u : Domain r s t) : Point p := T.f u.1 u.2.1 u.2.2

def NoZero : Prop := ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → T.f x y z ≠ 0

theorem uniform (hr : 0<r) (hs : 0<s) (ht : 0<t) (h : T.NoZero) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ region r s t, ∀ v ∈ region r s t, dist u v < δ →
      dist (T.output u) (T.output v) < ‖T.output u‖ := by
  have hc : ContinuousOn T.output (region r s t) := T.hc.continuousOn
  obtain ⟨u,hu,hm⟩ := (region_compact r s t).exists_isMinOn
    (region_nonempty hr hs ht) hc.norm
  have hp : 0 < ‖T.output u‖ := norm_pos_iff.mpr <|
    h _ _ _ (shell_ne_zero hu.1) (shell_ne_zero hu.2.1) (shell_ne_zero hu.2.2)
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuousOn_iff.mp
    ((region_compact r s t).uniformContinuousOn_of_continuous hc) _ hp
  exact ⟨δ,hδ,fun x hx y hy he => (hc' _ hx _ hy he).trans_le (hm hx)⟩

variable [NeZero r] [NeZero s] [NeZero t] [NeZero p]

theorem small_constant {δ : ℝ}
    (h : ∀ u ∈ region r s t, ∀ v ∈ region r s t, dist u v < δ →
      dist (T.output u) (T.output v) < ‖T.output u‖)
    {a b c : ℝ} (ha : a < δ) (hb : b < δ) (hc : c < δ)
    (x : List (Point r)) (y : List (Point s)) (z : List (Point t))
    (hnx : x ≠ []) (hny : y ≠ []) (hnz : z ≠ [])
    (hx : Mesh (shell r) a x) (hy : Mesh (shell s) b y) (hz : Mesh (shell t) c z) :
    ∃ m ∈ T.marks, ∃ v, Fixed m (x,y,z) v := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil x hnx
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil y hny
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil z hnz
  let u : Domain r s t := (i,j,k)
  have hu : u ∈ region r s t := ⟨hx.inside _ hi,hy.inside _ hj,hz.inside _ hk⟩
  let d := largest (T.output u)
  refine ⟨T.stamp d,T.mem.mpr ⟨d,rfl⟩,signBit (T.output u d),?_⟩
  intro i' hi' j' hj' k' hk'
  let v : Domain r s t := (i',j',k')
  have hv : v ∈ region r s t := ⟨hx.inside _ hi',hy.inside _ hj',hz.inside _ hk'⟩
  have he : dist u v < δ := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_lt ((hx.diam i hi i' hi').trans_lt ha) (max_lt
      ((hy.diam j hj j' hj').trans_lt hb) ((hz.diam k hk k' hk').trans_lt hc))
  have hh := (dist_le_pi_dist (T.output u) (T.output v) d).trans_lt (h u hu v hv he)
  rw [Real.dist_eq,← largest_norm (T.output u)] at hh
  exact scalar_near hh

end Test

theorem mixed_zero (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (χ : Fin p → Character) (hp : p=r+s+t-3)
    (h : coeff (List.ofFn χ) (r-1) (s-1) (t-1)=true)
    (f : (Fin r → ℝ) → (Fin s → ℝ) → (Fin t → ℝ) → Fin p → ℝ)
    (hc : Continuous (fun u : Domain r s t => f u.1 u.2.1 u.2.2))
    (hx : ∀ x y z i, f (-x) y z i = if (χ i).1 then -f x y z i else f x y z i)
    (hy : ∀ x y z i, f x (-y) z i = if (χ i).2.1 then -f x y z i else f x y z i)
    (hz : ∀ x y z i, f x y (-z) i = if (χ i).2.2 then -f x y z i else f x y z i) :
    ∃ x y z, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ f x y z = 0 := by
  by_contra! hn
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero s := ⟨hs.ne'⟩
  have : NeZero t := ⟨ht.ne'⟩
  have : NeZero p := by
    constructor
    intro he
    obtain ⟨u,hu⟩ := region_nonempty hr hs ht
    exact hn _ _ _ (shell_ne_zero hu.1) (shell_ne_zero hu.2.1)
      (shell_ne_zero hu.2.2) (by funext i; have hi := i.isLt; omega)
  let T : Test r s t p := ⟨χ,f,hc,hx,hy,hz⟩
  obtain ⟨δ,hδ,hc'⟩ := T.uniform hr hs ht hn
  obtain ⟨a,ha⟩ := fine_scale r hδ
  obtain ⟨b,hb⟩ := fine_scale s hδ
  obtain ⟨c,hc''⟩ := fine_scale t hδ
  refine contradiction_of_fixed (refinedFamily r a) (refinedFamily s b) (refinedFamily t c)
    T.laws (i:=r-1) (j:=s-1) (k:=t-1) ?_ ?_ ?_ ?_ ?_
    (T.small_constant hc' ha hb hc'')
  · change r-1 < r
    omega
  · change s-1 < s
    omega
  · change t-1 < t
    omega
  · rw [T.marks_length]
    omega
  rw [T.marks_rules]
  exact h

end TensorFrontiers.TR19.Hopf
