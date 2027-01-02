import RgUnit

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

inductive Path (S : Set V) (start : V) : V → Prop
| refl : Path S start start
| edge {v w} : Path S start v → v ∈ S → w ∈ S → B v w ≠ 0 → Path S start w

def Connected (S : Set V) :=
  ∀ u ∈ S, ∀ v ∈ S, Path B S u v

def Preserves (A : Module.End K V) :=
  ∀ v w, B (A v) w + B v (A w) = 0

def Bracket (L : Submodule K (Module.End K V)) :=
  ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L

theorem across {S : Set V} (span : Submodule.span K S = ⊤)
    (Q : Module.End K V → Module.End K V → Prop)
    (zero : Q 0 0)
    (plus : ∀ X Y U W, Q X Y → Q U W → Q (X+U) (Y+W))
    (scale : ∀ c : K, ∀ X Y, Q X Y → Q (c • X) (c • Y))
    (root : ∀ u ∈ S, ∀ v ∈ S, Q (mat B u v) (mat B v u)) (u v : V) :
    Q (mat B u v) (mat B v u) := by
  have vec (w : V) : w ∈ Submodule.span K S := by rw [span]; exact Submodule.mem_top
  have mz (w : V) : mat B 0 w = 0 := by
    apply LinearMap.ext; intro z; simp [mat_apply]
  have zm (w : V) : mat B w 0 = 0 := by
    apply LinearMap.ext; intro z; simp [mat_apply]
  refine Submodule.span_induction (p := fun x _ => Q (mat B x v) (mat B v x))
    ?_ ?_ ?_ ?_ (vec u)
  · intro x hx
    refine Submodule.span_induction (p := fun y _ => Q (mat B x y) (mat B y x))
      (root x hx) ?_ ?_ ?_ (vec v)
    · rw [zm,mz]; exact zero
    · intro y z _ _ h g; rw [mat_ar,mat_al]; exact plus _ _ _ _ h g
    · intro c y _ h; rw [mat_sr,mat_sl]; exact scale c _ _ h
  · rw [mz,zm]; exact zero
  · intro x y _ _ h g; rw [mat_al,mat_ar]; exact plus _ _ _ _ h g
  · intro c x _ h; rw [mat_sl,mat_sr]; exact scale c _ _ h

end RootGroups
