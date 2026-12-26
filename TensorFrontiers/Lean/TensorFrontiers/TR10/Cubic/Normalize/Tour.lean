module

public import TensorFrontiers.TR10.Cubic.Normalize.FaceCheck

/-! A checked cyclic enumeration determines the required edge-link permutation. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {κ α : Type} {n : ℕ}

theorem rotate_iter (hn : 0 < n) (t : Fin n) :
    (finRotate n)^[t.val] ⟨0,hn⟩ = t := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,hk⟩ := t
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Fin.val_mk, Function.iterate_succ_apply', ih (by omega)]
      exact finRotate_of_lt (by omega)

variable [Fintype κ] [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {V : Submodule ℂ (α → ℂ)} {i j : α}
    {f : Fin n → κ} {a b : Fin n → α}

/-- A non-repeating cyclic listing, with enough local information to
recover the full edge wheel. -/
structure Tour (p : κ → α → ℂ) (i j : α) (f : Fin n → κ) (a b : Fin n → α) : Prop where
  positive : 0 < n
  distinct : i ≠ j
  occurs : ∀ t, p (f t) i ≠ 0 ∧ p (f t) j ≠ 0
  complete : ∀ u, p u i ≠ 0 → p u j ≠ 0 → ∃ t, f t = u
  injective : Function.Injective f
  ends : ∀ t, a t ≠ b t
  other : ∀ t, supp (p (f t)) \ {i,j} = {a t, b t}
  panel : ∀ t, Panel p (f t) (f (finRotate n t))
  next : ∀ t, b (finRotate n t) = a t

namespace Tour

omit [Fintype κ] in
theorem swap (h : Tour p i j f a b) : Tour p j i f a b := by
  refine ⟨h.positive,h.distinct.symm,fun t => (h.occurs t).symm,
    fun u hu hj => h.complete u hj hu,h.injective,h.ends,?_,h.panel,h.next⟩
  intro t
  rw [pair_comm j i,h.other]

noncomputable def equiv (h : Tour p i j f a b) : Fin n ≃ ↥(edge p i j) :=
  Equiv.ofBijective
    (fun t => ⟨f t,mem_filter.mpr ⟨mem_univ _,h.occurs t⟩⟩)
    ⟨fun _ _ he => h.injective (congrArg Subtype.val he), fun u => by
      obtain ⟨t,ht⟩ := h.complete u (in_edge u).1 (in_edge u).2
      exact ⟨t,Subtype.ext ht⟩⟩

theorem equiv_val (h : Tour p i j f a b) (t : Fin n) : (h.equiv t).val = f t := rfl

noncomputable def shift (h : Tour p i j f a b) : Equiv.Perm ↥(edge p i j) :=
  h.equiv.symm.trans ((finRotate n).trans h.equiv)

theorem shift_apply (h : Tour p i j f a b) (t : Fin n) :
    h.shift (h.equiv t) = h.equiv (finRotate n t) := by
  simp only [shift, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem only (h : Tour p i j f a b) (ht : Tetra p V) (h2 : TwoSided p)
    (t : Fin n) (u : κ) (hu : u ≠ f t) (hu' : u ≠ f (finRotate n t)) :
    p u i * p u j * p u (a t) = 0 := by
  have ha : a t ∈ supp (p (f t)) ∧ a t ≠ i ∧ a t ≠ j := by
    have hmem : a t ∈ supp (p (f t)) \ ({i,j} : Finset α) := by
      rw [h.other]
      simp
    simpa only [mem_sdiff,mem_insert,mem_singleton,not_or] using hmem
  have hb : a t ∈ supp (p (f (finRotate n t))) := by
    rw [← h.next]
    have hmem : b (finRotate n t) ∈ supp (p (f (finRotate n t))) \ ({i,j} : Finset α) := by
      rw [h.other]
      simp
    exact (mem_sdiff.mp hmem).1
  refine triangle_zero h2 (panel_ne ht (h.panel t)) h.distinct ha.2.1.symm
    ha.2.2.symm ?_ u hu hu'
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact mem_inter.mpr ⟨in_supp.mpr (h.occurs _).1,in_supp.mpr (h.occurs _).1⟩
  · exact mem_inter.mpr ⟨in_supp.mpr (h.occurs _).2,in_supp.mpr (h.occurs _).2⟩
  exact mem_inter.mpr ⟨ha.1,hb⟩

theorem cycle (h : Tour p i j f a b) (u : ↥(edge p i j)) :
    ∃ m : ℕ, (h.shift^[m]) (h.equiv ⟨0,h.positive⟩) = u := by
  obtain ⟨t,rfl⟩ := h.equiv.surjective u
  have hh (m : ℕ) : (h.shift^[m]) (h.equiv ⟨0,h.positive⟩) =
      h.equiv ((finRotate n)^[m] ⟨0,h.positive⟩) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,h.shift_apply]
  exact ⟨t.val,(hh _).trans (congrArg h.equiv (rotate_iter h.positive t))⟩

noncomputable def wheel (h : Tour p i j f a b) (ht : Tetra p V) (h2 : TwoSided p) :
    Wheel p i j where
  distinct := h.distinct
  first := h.equiv ⟨0,h.positive⟩
  prev := h.shift
  L := fun u => a (h.equiv.symm u)
  R := fun u => b (h.equiv.symm u)
  ends := fun _ => h.ends _
  other := by
    intro u
    obtain ⟨t,rfl⟩ := h.equiv.surjective u
    rw [h.equiv_val,Equiv.symm_apply_apply,h.other]
  panel := by
    intro u
    obtain ⟨t,rfl⟩ := h.equiv.surjective u
    rw [h.shift_apply]
    exact h.panel t
  different := by
    intro u
    obtain ⟨t,rfl⟩ := h.equiv.surjective u
    rw [h.shift_apply]
    exact panel_ne ht (h.panel t)
  next := by
    intro u
    obtain ⟨t,rfl⟩ := h.equiv.surjective u
    rw [h.shift_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h.next]
  only := by
    intro u
    obtain ⟨t,rfl⟩ := h.equiv.surjective u
    rw [h.shift_apply,Equiv.symm_apply_apply]
    exact h.only ht h2 t
  cycle := h.cycle

theorem wheel_prev (h : Tour p i j f a b) (ht : Tetra p V) (h2 : TwoSided p)
    (t : Fin n) : ((h.wheel ht h2).prev (h.equiv t)).val = f (finRotate n t) :=
  congrArg Subtype.val (h.shift_apply t)

end Tour

end TensorFrontiers.TR10.Cubic.Normalize.Sparse
