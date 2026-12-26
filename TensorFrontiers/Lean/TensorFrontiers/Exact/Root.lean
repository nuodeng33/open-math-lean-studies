module

public import TensorFrontiers.Exact.Table

/-! Select the left endpoint of a closed upper ray. The candidate
polynomials are over the integers and independent of the answer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.RealProjection Polynomial Set Filter Topology
open scoped Polynomial Classical

namespace TensorFrontiers.Exact

variable {ι : Type*}

def axis (i : ι) (s : ℝ) := Function.update (fun _ : ι => (0:ℝ)) i s

@[simp] theorem axis_self (i : ι) (s : ℝ) : axis i s i = s := by simp [axis]

def univariate (i : ι) : ZPoly ι →+* ℤ[X] :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (fun j => if j = i then X else 0)

theorem axis_eval (i : ι) (p : ZPoly ι) (s : ℝ) :
    (Polynomial.map (Int.castRingHom ℝ) (univariate i p)).eval s = atPoint (axis i s) p := by
  have h : (Polynomial.eval₂RingHom (Int.castRingHom ℝ) s).comp (univariate i) =
      atPoint (axis i s) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [univariate]
    · intro j
      by_cases hj : j = i
      · subst j; simp [axis, univariate]
      simp [axis, univariate, hj, Function.update_of_ne]
  rw [eval_map]
  exact DFunLike.congr_fun h p

namespace Test

def polynomials (A : Test ι) (i : ι) := A.guards.image (univariate i)

def boundaryRoots (A : Test ι) (i : ι) :=
  zeros ((A.polynomials i).image (Polynomial.map (Int.castRingHom ℝ)))

def candidates (A : Test ι) (i : ι) :=
  (A.boundaryRoots i).filter (fun t => A.accepts (axis i t))

def firstRoot (A : Test ι) (i : ι) : ℝ :=
  if h : (A.candidates i).Nonempty then (A.candidates i).min' h else 0

variable {A : Test ι} {i : ι} {r : ℝ}

theorem neighborhood (hr : r ∉ A.boundaryRoots i) :
    ∀ᶠ s in 𝓝 r, Agrees A.guards (atPoint (axis i r)) (atPoint (axis i s)) := by
  unfold Agrees
  rw [Finset.eventually_all]
  intro p hp
  simp_rw [← axis_eval]
  let f := Polynomial.map (Int.castRingHom ℝ) (univariate i p)
  by_cases h : f = 0
  · change ∀ᶠ s in 𝓝 r, SameSign (f.eval r) (f.eval s)
    simp only [h, eval_zero]
    exact Eventually.of_forall fun _ => SameSign.refl _
  have hn : f.eval r ≠ 0 := by
    intro hz
    apply hr
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hp), Multiset.mem_toFinset.mpr ((mem_roots h).mpr hz)⟩
  rcases hn.lt_or_gt with hneg | hpos
  · exact (f.continuous.continuousAt.eventually (gt_mem_nhds hneg)).mono
      fun _ ht => SameSign.strict_neg hneg ht
  exact (f.continuous.continuousAt.eventually (lt_mem_nhds hpos)).mono
    fun _ ht => SameSign.strict_pos hpos ht

theorem boundary_mem (hs : A.Sound) (h : ∀ s, A.accepts (axis i s) ↔ r ≤ s) :
    r ∈ A.boundaryRoots i := by
  by_contra hn
  have hu : ∀ᶠ s in 𝓝[<] r, s < r := self_mem_nhdsWithin
  obtain ⟨s, ht, he⟩ := (hu.and
    ((neighborhood hn).filter_mono nhdsWithin_le_nhds)).exists
  exact ht.not_ge ((h s).mp ((hs _ _ he).mp ((h r).mpr le_rfl)))

theorem firstRoot_eq (hs : A.Sound) (h : ∀ s, A.accepts (axis i s) ↔ r ≤ s) :
    A.firstRoot i = r := by
  have hr : r ∈ A.candidates i :=
    Finset.mem_filter.mpr ⟨boundary_mem hs h, (h r).mpr le_rfl⟩
  have hn : (A.candidates i).Nonempty := ⟨r, hr⟩
  rw [firstRoot, dite_eq_left hn]
  exact le_antisymm (Finset.min'_le _ _ hr)
    ((h _).mp (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2)

theorem integer_root (hs : A.Sound) (h : ∀ s, A.accepts (axis i s) ↔ r ≤ s) :
    ∃ p ∈ A.polynomials i, p ≠ 0 ∧ p.eval₂ (Int.castRingHom ℝ) r = 0 := by
  obtain ⟨f, hf, hr⟩ := Finset.mem_biUnion.mp (boundary_mem hs h)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
  have hr' := Multiset.mem_toFinset.mp hr
  have hn : p.map (Int.castRingHom ℝ) ≠ 0 := by
    rintro he
    simp [he] at hr'
  refine ⟨p, hp, fun e => hn (by rw [e, Polynomial.map_zero]), ?_⟩
  rw [← eval_map]
  exact (mem_roots hn).mp hr'

end Test
end TensorFrontiers.Exact
