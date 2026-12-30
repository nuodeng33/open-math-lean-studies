import Std

/-!
KummerInput/194, simultaneous choices after a fixed projection.
The objects D include the singular and thickened closed bases. Covers
need not be irredundant. Existence and uniqueness are required only
on one finite cover at a time.
-/
namespace ClosedCover

universe u

structure Cover where
  D : Type u
  I : Type u
  X : D → Type u
  sub : D → D → Prop
  covers : D → List I → Prop
  finite : ∀ d, ∃ v, covers d v
  larger : ∀ d i j, covers d i → covers d (i ++ j)
  down : ∀ d e, sub e d → ∀ i, covers d i → covers e i
  pull : ∀ d e, sub e d → X d → X e
  fits : ∀ d, I → X d → Prop
  P : ∀ d, X d → X d
  agrees : ∀ d i, covers d i → ∃ x, ∀ b ∈ i, fits d b x
  fixed : ∀ d i, covers d i → ∀ x y, (∀ b ∈ i, fits d b x) →
    (∀ b ∈ i, fits d b y) → P d x = P d y
  restrict : ∀ d e h b x, fits d b x → fits e b (pull d e h x)
  natural : ∀ d e h x, pull d e h (P d x) = P e (pull d e h x)

variable (C : Cover)
def On (d : C.D) (x : C.X d) : Prop :=
  ∃ i, C.covers d i ∧ ∀ b ∈ i, C.fits d b x

theorem someOn (d : C.D) : ∃ x, On C d x := by
  obtain ⟨i, hi⟩ := C.finite d
  obtain ⟨x,hx⟩ := C.agrees d i hi
  exact ⟨x,i,hi,hx⟩

theorem fixedOn (d : C.D) (x y : C.X d) (hx : On C d x) (hy : On C d y) :
    C.P d x = C.P d y := by
  obtain ⟨i,hi,h1⟩ := hx
  obtain ⟨j,hj,h2⟩ := hy
  obtain ⟨z,hz⟩ := C.agrees d (i ++ j) (C.larger _ _ _ hi)
  have hz1 : ∀ b ∈ i, C.fits d b z := fun b hb =>
    hz b (List.mem_append.mpr (.inl hb))
  have hz2 : ∀ b ∈ j, C.fits d b z := fun b hb =>
    hz b (List.mem_append.mpr (.inr hb))
  exact (C.fixed d i hi _ _ h1 hz1).trans (C.fixed d j hj _ _ hz2 h2)

theorem equalAfterPull (d e : C.D) (h : C.sub e d) (x : C.X d) (y : C.X e)
    (hx : On C d x) (hy : On C e y) : C.pull d e h (C.P d x) = C.P e y := by
  obtain ⟨i,hi,hx'⟩ := hx
  have hp : On C e (C.pull d e h x) := ⟨i,C.down d e h i hi,
    fun b hb => C.restrict _ _ h _ _ (hx' b hb)⟩
  rw [C.natural]
  exact fixedOn C e _ _ hp hy

theorem simultaneous :
    ∃ f : ∀ d, C.X d,
      (∀ d x, On C d x → f d = C.P d x) ∧
      ∀ d e h, C.pull d e h (f d) = f e := by
  let f := fun d => Classical.choose (someOn C d)
  have hf : ∀ d, On C d (f d) := fun d => Classical.choose_spec (someOn C d)

  exact ⟨fun d => C.P d (f d), fun d x hx => fixedOn C d _ _ (hf d) hx,
    fun d e h => equalAfterPull C d e h _ _ (hf d) (hf e)⟩

theorem simultaneousUnique (f g : ∀ d, C.X d)
    (hf : ∀ d x, On C d x → f d = C.P d x)
    (hg : ∀ d x, On C d x → g d = C.P d x) : f = g := by
  funext d
  obtain ⟨x,hx⟩ := someOn C d
  exact (hf d x hx).trans (hg d x hx).symm

#print axioms someOn
#print axioms fixedOn
#print axioms equalAfterPull
#print axioms simultaneous
#print axioms simultaneousUnique

end ClosedCover
