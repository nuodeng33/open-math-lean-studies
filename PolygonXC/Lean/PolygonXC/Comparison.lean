module

public import PolygonXC.Normalize
public import PolygonXC.Select
public import PolygonXC.Share

/-! Simultaneous endpoint comparisons on the separated groups selected by the recursion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC

theorem compare_rows {n m k : ℕ} {x y s : Fin n → ℝ} {b : Samples n m k}
    (hx : Chain x y) (hs : Supports x y s) (h : Spread x s b) :
    ComparableRows x y s b := by
  let p : Axis (Fin n) := ⟨x,y,s,hx.mono,hs.1,hs.2⟩
  let q : Frame (Fin n) (Fin k) :=
    { L := fun i j => b i j ⊥
      R := fun i j => b i j ⊤
      strict := fun i j => h.inside i j bot_lt_top
      next := fun i a c e => h.between i a c e _ _
      apart := fun i j e a c => h.apart i j e a c _ _ }
  intro u
  have hv (i : Fin k) : q.Has i (b i 2 u) :=
    ⟨(h.inside i 2).monotone bot_le, (h.inside i 2).monotone le_top⟩
  exact q.scale_all p (fun i => b i 2 u) hv h.alongX h.alongS h.alongH

theorem block_bound : BlockBound := by
  intro n m k x y s b hx hs h
  exact patch_bound n m k x y s b hx hs h (compare_rows hx hs h)

theorem chain_bound : ChainBound 4194464 :=
  Selection.explicit_bound (fun h => h.supports) block_bound

end PolygonXC
