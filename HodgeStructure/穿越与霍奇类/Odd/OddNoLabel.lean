import OddCone

noncomputable section
namespace OddCube
variable {V W : Type}

variable {n : ℕ} {ε : ℝ} {d : ℕ}

def Colors (C : Cube d → Mark n) (ε : ℝ) : Prop :=
  (∀ x, Shell (d-1) x → C (-x) = swap (C x)) ∧
  (∀ x y, Shell (d-1) x → Shell (d-1) y → (∀ j, |x j - y j| ≤ ε) →
    (C x).1 = (C y).1 → (C x).2 = (C y).2)

theorem marksCorrect {C : Cube d → Mark n} (h : Colors C ε) :
    Correct Neg.neg (Tiny ε (d-1)) C := by
  constructor
  · intro l hl
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x hx => h.1 _ (hl.1 x hx)
  · intro l hl a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    apply h.2 _ _ (hl.1 x hx) (hl.1 y hy)
    intro j
    exact abs_le.mpr (by constructor <;> linarith [hl.2 x hx y hy j,hl.2 y hy x hx j])

theorem firstPole (he : 0 < ε) :
    Tiny ε 0 [pole (0 : Fin (n+1))] := by
  constructor
  · intro x hx
    rw [List.mem_singleton.mp hx]
    refine ⟨?_,⟨0,by simp [pole]⟩,?_⟩
    · intro j
      unfold pole
      split <;> simp
    · intro j hj
      have g : j ≠ 0 := by intro hg; subst j; simp at hj
      simp [pole,g]
  · intro x hx y hy j
    rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy]
    exact le_add_of_nonneg_right he.le

theorem forbidden (C : Cube (n+1) → Mark n) (he : 0 < ε) (hc : Colors C ε) : False := by
  cases n with
  | zero => exact Fin.elim0 (C 0).1
  | succ m =>
    refine noMarks (fun _ => neg_neg _) (marksCorrect hc) (Tiny ε)
      (pole (0 : Fin (m+1+1))) (firstPole he) (fun _ _ _ hl => reflect hl)
      (fun i hi _ hl => cap_mono (by omega : i ≤ m+1+1-1) hl) ?_
    exact fun i hi g => contracts g (by omega) he

end OddCube
