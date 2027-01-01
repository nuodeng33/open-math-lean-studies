import HbLift

namespace HiggsBlocks
variable {W Y Z : Type}
variable [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup Z] [Module ℚ Z]
variable {N : Module.End ℚ W} {E : W →ₗ[ℚ] Y} {D : Y →ₗ[ℚ] W}

variable {k : ℕ}

theorem faithful (h : Link N E D) (nil : ∀ v, (N^k) v = 0) :
    Function.Injective E := by
  intro x y e
  exact (undo_left h x k (nil x)).symm.trans ((congrArg (fun z => undo N k (D z)) e).trans
                                                 (undo_left h y k (nil y)))

theorem detect (h : Link N E D) (nil : ∀ v, (N^k) v = 0) (x : Y) :
    braid E D x = x ↔ D x = 0 := by
  rw [move,add_eq_left]
  exact ⟨fun e => faithful h nil (e.trans E.map_zero.symm), fun e => by rw [e,map_zero]⟩

theorem cover (h : Link N E D) (nil : ∀ v, (N^k) v = 0) (x : Y) :
    ∃! v, braid E D (x - E v) = x - E v := by
  simp_rw [detect h nil,map_sub,sub_eq_zero]
  exact ⟨undo N k (D x), (undo_right h _ k (nil _)).symm, fun y e => by
    rw [e]; exact (undo_left h _ k (nil y)).symm⟩

theorem values (h : Link N E D) (nil : ∀ v, (N^k) v = 0) (v : W) :
    ∃ y, braid E D y - y = E v := by
  refine ⟨E (undo N k v),?_⟩
  rw [move,undo_right h _ k (nil v),add_sub_cancel_left]

end HiggsBlocks
