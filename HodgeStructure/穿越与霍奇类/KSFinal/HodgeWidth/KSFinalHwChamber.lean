import KSFinalHwCriterion

namespace KSFinal
namespace HodgeWidth

variable {ι α : Type*} {S : Set (Vec ι)}

/-- The simple coroot readings need be additive only on the actual
weight lattice. They do not have to extend integrally to all coordinates. -/
structure Chamber (S : Set (Vec ι)) (α : Type*) where
  root : α → Vec ι
  reading : α → Vec ι → ℤ
  height : Vec ι →+ ℤ
  positive : ∀ i, 0 < height (root i)
  additive : ∀ i x y, Reach S x → Reach S y →
    reading i (x+y) = reading i x + reading i y
  reflect_mem : ∀ i s, s ∈ S → s - reading i s • root i ∈ S
  string_mem : ∀ i s, s ∈ S → 0 < reading i s → s - root i ∈ S

namespace Chamber

variable (c : Chamber S α)

def dominant (x : Vec ι) : Prop := ∀ i, 0 ≤ c.reading i x

def reflect (i : α) (x : Vec ι) := x - c.reading i x • c.root i

theorem zero (i : α) : c.reading i 0 = 0 := by
  have h := c.additive i 0 0 ⟨0,Word.nil⟩ ⟨0,Word.nil⟩
  rw [add_zero] at h
  omega

theorem reflect_add (i : α) {x y : Vec ι} (a : Reach S x) (b : Reach S y) :
    c.reflect i (x+y) = c.reflect i x + c.reflect i y := by
  unfold reflect
  rw [c.additive _ _ _ a b,add_smul]
  abel

theorem reflected (i : α) {n : ℕ} {x : Vec ι} (h : Word S n x) :
    Word S n (c.reflect i x) := by
  induction h with
  | nil => simpa [reflect,c.zero] using (Word.nil (S := S))
  | step hs hw ih =>
    rw [c.reflect_add _ ⟨1,single hs⟩ ⟨_,hw⟩]
    exact Word.step (c.reflect_mem i _ hs) ih

theorem shift_bound (sig : Signs S) (i : α) {s : Vec ι} (hs : s ∈ S) :
    c.reading i s ≤ 1 := by
  by_contra! big
  have pos : 0 < c.reading i s := by omega
  obtain ⟨j,hj⟩ : ∃ j, c.root i j ≠ 0 := by
    by_contra! no
    have z : c.root i = 0 := funext no
    have := c.positive i
    rw [z, map_zero] at this
    omega
  have orig := sig _ hs j
  have h := sig _ (c.string_mem i s hs pos) j
  have q := sig _ (c.reflect_mem i s hs) j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h q
  have r : c.root i j = 2 ∨ c.root i j = -2 := by omega
  rcases r with e|e <;> rw [e] at q <;> omega

end Chamber

end HodgeWidth
end KSFinal
