module

public import LogRank.FeaturesExposure
public import LogRank.LargeBlockLibrary

/-!
Low-degree tests on each side need only produce a nonempty product on
which a small list of low-rank blocks suffices. The product need not
have large density. All tests are in the original row and column bits.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
variable {X Y I : Type} {f : X → Y → Bool} {S U : Finset X} {T V : Finset Y}
  {s d k : ℕ}

def Tiles (f : X → Y → Bool) (U : Finset X) (V : Finset Y) (s k : ℕ) : Prop :=
  ∃ (I : Type) (i : Fintype I), @Fintype.card I i ≤ k ∧
    ∃ (L : I → Finset X) (R : I → Finset Y),
      (∀ x ∈ U, ∀ y ∈ V, ∃ i, x ∈ L i ∧ y ∈ R i) ∧
      ∀ i, (bitMatrix (fun x : ↥(L i) => fun y : ↥(R i) => f x y)).rank ≤ s

def Patch [Fintype X] [Fintype Y] (f : X → Y → Bool) (d s k : ℕ) : Prop :=
  ∃ U V, Exposes (features f d) Finset.univ U ∧
    Exposes (features (Function.swap f) d) Finset.univ V ∧ Tiles f U V s k

theorem features_expose_all [Fintype X] [Nonempty X] (f : X → Y → Bool) (d : ℕ) :
    Exposes (features f d) Finset.univ Finset.univ := by
  let w : Fin d → Option Y := fun _ => none
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨(features f d).col w, Submodule.subset_span (Set.mem_range_self _),
    ⟨x, Finset.mem_univ x, (features_one f d x).trans_ne one_ne_zero⟩, fun _ h _ => h⟩

theorem patch_of_covers [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {n m : ℕ} (h₀ : Covers f false n) (h₁ : Covers f true m) (d : ℕ) :
    Patch f d 1 (n+m) := by
  obtain ⟨L,R,_,hc,ht⟩ := rectangles_of_covers h₀ h₁ Finset.univ Finset.univ
  refine ⟨_,_,features_expose_all f d, features_expose_all (Function.swap f) d,
    Fin n ⊕ Fin m, inferInstance, by simp, L, R, ht, fun i => ?_⟩
  obtain ⟨b,hb⟩ := hc i
  exact (bit_block_rank (f := f) (b := b) (Subtype.val : ↥(L i) → X)
    (Subtype.val : ↥(R i) → Y) (fun x y => hb x x.property y y.property)).trans
      (by cases b <;> decide)

theorem Tiles.choose_side [Fintype X] [Fintype Y] (h : Tiles f U V s k) :
    Library (Thin f (((bitMatrix f).rank+s)/2)) U k ∨
    Library (Thin (Function.swap f) (((bitMatrix f).rank+s)/2)) V k := by
  obtain ⟨J, inst, hj, L, R, hc, he⟩ := h
  exact (library_of_rectangles L R hc (fun i => thin_of_rank_block _ _ (he i))).imp
    (fun hl => hl.mono hj) (fun hr => hr.mono hj)

def ambient (U : Finset ↥S) : Finset X :=
  U.map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_ambient {U : Finset ↥S} {x : X} :
    x ∈ ambient U ↔ ∃ z ∈ U, z.val = x := Finset.mem_map

theorem ambient_mem {U : Finset ↥S} {z : ↥S} (hz : z ∈ U) : z.val ∈ ambient U :=
  mem_ambient.mpr ⟨z,hz,rfl⟩

private def recover {U : Finset ↥S} (z : ↥(ambient U)) : ↥U :=
  ⟨(mem_ambient.mp z.property).choose, (mem_ambient.mp z.property).choose_spec.1⟩

private theorem recover_val {U : Finset ↥S} (z : ↥(ambient U)) :
    (recover z).val.val = z.val := (mem_ambient.mp z.property).choose_spec.2

def block (f : X → Y → Bool) (S : Finset X) (T : Finset Y) : ↥S → ↥T → Bool :=
  fun x y => f x y

theorem Tiles.ambient {A : Finset ↥S} {B : Finset ↥T}
    (h : Tiles (block f S T) A B s k) :
    Tiles f (LogRank.ambient A) (LogRank.ambient B) s k := by
  obtain ⟨J, inst, hj, L, R, hc, he⟩ := h
  refine ⟨J, inst, hj, fun i => LogRank.ambient (L i), fun i => LogRank.ambient (R i),
    fun x hx y hy => ?_, fun i => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_ambient.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_ambient.mp hy
    obtain ⟨i, hi, hi'⟩ := hc z hz w hw
    exact ⟨i, ambient_mem hi, ambient_mem hi'⟩
  · have hp := rank_pullInputs (block (block f S T) (L i) (R i))
      (recover (U := L i)) (recover (U := R i))
    simp only [block, recover_val] at hp
    exact hp.trans (he i)

theorem Exposes.ambient {A : Finset ↥S}
    (h : Exposes (features (block f S T) d) Finset.univ A) :
    Exposes (features f d) S (LogRank.ambient A) := by
  unfold block at h
  rw [features_restrict f d (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)] at h
  exact h.lift _ (fun _ ha => ambient_mem ha)

/-- Both low-degree tests can depend on the two *public* remaining sets.
The resulting one-sided family is fixed across all the subfamilies on
the chosen side. -/
theorem detectable_of_patches [Fintype X] [Fintype Y]
    (h : ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
      Patch (block f S T) d s k) :
    Detectable (features f d) (Thin f (((bitMatrix f).rank+s)/2)) k ∨
      Detectable (features (Function.swap f) d)
        (Thin (Function.swap f) (((bitMatrix f).rank+s)/2)) k := by
  by_cases hl : Detectable (features f d) (Thin f (((bitMatrix f).rank+s)/2)) k
  · exact Or.inl hl
  unfold Detectable at hl
  push Not at hl
  obtain ⟨S, hs, hbad⟩ := hl
  right
  intro T ht
  obtain ⟨U, V, hu, hv, hb⟩ := h S T hs ht
  have hv' : Exposes (features (block (Function.swap f) T S) d) Finset.univ V := hv
  exact ⟨ambient V, hv'.ambient, hb.ambient.choose_side.resolve_left (hbad _ hu.ambient)⟩

end LogRank
