import KSFullReflection
namespace KSClifford.System
variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System K I N)

def regular (w : Fin 4 → I → K) := ∀ i, F.dot (w i) (w i) ≠ 0

def move (w : Fin 4 → I → K) (x : I → K) :=
    F.twiceV (w 2) (w 3) (F.twiceV (w 0) (w 1) x)

def orthonormal (x y : I → K) :=
   F.dot x x = 1 ∧ F.dot y y = 1 ∧ F.dot x y = 0

theorem movePres (w : Fin 4 → I → K) (hw : F.regular w) (x y : I → K) :
    F.dot (F.move w x) (F.move w y) = F.dot x y := by
  rw [move,move,F.twicePres _ _ (hw 2) (hw 3),F.twicePres _ _ (hw 0) (hw 1)]

theorem moveFrames (w : Fin 4 → I → K) (hw : F.regular w)
    {x y : I → K} (h : F.orthonormal x y) :
    F.orthonormal (F.move w x) (F.move w y) := by
  unfold orthonormal
  simp only [F.movePres _ hw]
  exact h

theorem align [CharZero K] (x y p q a : I → K) (hxy : F.orthonormal x y)
    (hpq : F.orthonormal p q) (ha : F.dot a a = 1) (hp : F.dot p a = 0)
    (hq : F.dot q a = 0) :
    ∃ w, F.regular w ∧ F.move w x = p ∧ F.move w y = q := by
  obtain ⟨u,v,hu,hv,hx,_⟩ := F.pair x p q hxy.1 hpq.1 hpq.2.1 hpq.2.2
  let y' := F.twiceV u v y
  have hy : F.dot y' y' = 1 := (F.twicePres u v hu hv y y).trans hxy.2.1
  have py : F.dot p y' = 0 := by
    rw [←hx]
    exact (F.twicePres _ _ hu hv x y).trans hxy.2.2
  obtain ⟨r,s,hr,hs,hq',keep⟩ := F.pair y' q a hy hpq.2.1 ha hq
  refine ⟨![u,v,r,s], ?_, ?_, hq'⟩
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hr
    · exact hs
  · change F.twiceV r s (F.twiceV u v x) = p
    rw [hx,keep p py hpq.2.2 hp]

end KSClifford.System
