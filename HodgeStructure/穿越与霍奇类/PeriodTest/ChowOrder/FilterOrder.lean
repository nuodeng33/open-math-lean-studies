import Mathlib.Data.Fintype.EquivFin

/-! One evaluation-kernel filtration at each step. The next order may depend on
the slot selected on the present branch of the associated graded. -/
namespace FilterOrder

abbrev Rank (m : ℕ) := Equiv.Perm (Fin m)
abbrev Load (m : ℕ) := Fin m → ℕ

variable {m : ℕ}

def step (f : Load m) (r : Rank m) (i j : Fin m) : ℕ :=
  if j = i then f i + (r i).val + 1 else f j

def promote (i j : Fin m) : Fin m :=
  if j = i then ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  else if h : j.val < i.val then ⟨j.val + 1,by omega⟩ else j

theorem promote_inj (i : Fin m) : Function.Injective (promote i) := by
  intro a b h
  have e := congrArg Fin.val h
  unfold promote at e
  split_ifs at e <;> (try dsimp only at e) <;> omega

noncomputable def move (r : Rank m) (i : Fin m) : Rank m :=
  r.trans (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (promote_inj (r i))))

def Fits (f : Load m) (r : Rank m) (w : ℕ) : Prop :=
  ∀ i, f i + (r i).val + 1 ≤ w

theorem renew {f : Load m} {r : Rank m} {w : ℕ} (h : Fits f r w) (i : Fin m) :
    Fits (step f r i) (move r i) (w+1) := by
  intro j
  have a := h i
  have b := h j
  change step f r i j + (promote (r i) (r j)).val + 1 ≤ _
  unfold step promote
  split_ifs <;> simp_all only [Equiv.apply_eq_iff_eq] <;> omega

def Can (b : ℕ) : ℕ → Load m → Prop
  | 0, f => ∀ i, f i ≤ b
  | k+1, f => ∃ r : Rank m, ∀ i, Can b k (step f r i)

theorem bound (b k w : ℕ) (f : Load m) (r : Rank m)
    (h : Fits f r w) (hb : w + k ≤ b + 1) : Can b k f := by
  induction k generalizing w f r with
  | zero =>
    rw [Can]
    intro i
    have := h i
    omega
  | succ k ih =>
    rw [Can]
    exact ⟨r,fun i ↦ ih (w+1) _ _ (renew h i) (by omega)⟩

theorem repeat_at (b k : ℕ) (f : Load m) (h : Can b k f) (i : Fin m) :
    f i + k ≤ b := by
  induction k generalizing f with
  | zero =>
    rw [Can] at h
    exact h i
  | succ k ih =>
    rw [Can] at h
    obtain ⟨r,hr⟩ := h
    have := ih _ (hr i)
    simp only [step,ite_true] at this
    omega

theorem optimal (hm : 0 < m) (b k : ℕ) :
    Can b (k+1) (fun _ : Fin m ↦ 0) ↔ m+k ≤ b := by
  constructor
  · rw [Can]
    rintro ⟨r,hr⟩
    let j : Fin m := ⟨m-1,by omega⟩
    have a := repeat_at b k _ (hr (r.symm j)) (r.symm j)
    simp only [step,ite_true,Equiv.apply_symm_apply,j] at a
    omega
  · intro h
    exact bound b (k+1) m _ (Equiv.refl (Fin m))
      (fun i ↦ by simp only [Equiv.refl_apply,Nat.zero_add]; omega) (by omega)

end FilterOrder