module

public import LogRank.SquareSlotExpansion

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {a b n : ℕ}

def frontL (e : Fin a ⊕ Fin b ≃ Fin n) : Fin (a+1) ⊕ Fin b ≃ Fin (n+1) where
  toFun
    | .inl i => Fin.cases 0 (fun j => (e (.inl j)).succ) i
    | .inr i => (e (.inr i)).succ
  invFun := Fin.cases (.inl 0)
    (fun j => Sum.map Fin.succ id (e.symm j))
  left_inv := by
    rintro (i|i)
    · cases i using Fin.cases
      · rfl
      · simp
    simp
  right_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.cases_succ]
      generalize he : e.symm j = z
      have hj := e.symm_apply_eq.mp he
      cases z <;> simp [hj]

def frontR (e : Fin a ⊕ Fin b ≃ Fin n) : Fin a ⊕ Fin (b+1) ≃ Fin (n+1) where
  toFun
    | .inl i => (e (.inl i)).succ
    | .inr i => Fin.cases 0 (fun j => (e (.inr j)).succ) i
  invFun := Fin.cases (.inr 0)
    (fun j => Sum.map id Fin.succ (e.symm j))
  left_inv := by
    rintro (i|i)
    · simp
    cases i using Fin.cases
    · rfl
    simp
  right_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.cases_succ]
      generalize he : e.symm j = z
      have hj := e.symm_apply_eq.mp he
      cases z <;> simp [hj]

theorem Pattern.unshared {Z : Type} [Fintype Z] {d : ℕ} (p : Pattern n)
    (hp : p.l + p.r = n) (H : Op Z d) :
    ∃ e : Fin p.l ⊕ Fin p.r ≃ Fin n,
    ∀ (f g : Key Z d → ℝ) (y : Tape (Key Z d) n),
      raw H p f g y = read H f p.l (y ∘ e ∘ Sum.inl) * read H g p.r (y ∘ e ∘ Sum.inr) := by
  induction p with
  | nil =>
    exact ⟨finSumFinEquiv, fun f g y => by
      rw [raw_nil]
      exact (congrArg₂ (· * ·) (read_nil _ _ _) (read_nil _ _ _)).symm⟩
  | @left n p ih =>
    simp only [l,r] at hp
    obtain ⟨e,he⟩ := ih (by omega)
    refine ⟨frontL e, ?_⟩
    intro f g y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    have hl : Match.cons i x ∘ frontL e ∘ Sum.inl = Match.cons i (x ∘ e ∘ Sum.inl) := by
      funext j
      cases j using Fin.cases <;> rfl
    change raw H p.left f g (Match.cons i x) = read H f (p.l+1)
      (Match.cons i x ∘ frontL e ∘ Sum.inl) * read H g p.r (x ∘ e ∘ Sum.inr)
    rw [raw_left,hl,read_step,sum_mul]
    simp only [he,mul_assoc]
  | @right n p ih =>
    simp only [l,r] at hp
    obtain ⟨e,he⟩ := ih (by omega)
    refine ⟨frontR e, ?_⟩
    intro f g y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    have hr : Match.cons i x ∘ frontR e ∘ Sum.inr = Match.cons i (x ∘ e ∘ Sum.inr) := by
      funext j
      cases j using Fin.cases <;> rfl
    change raw H p.right f g (Match.cons i x) = read H f p.l (x ∘ e ∘ Sum.inl) *
      read H g (p.r+1) (Match.cons i x ∘ frontR e ∘ Sum.inr)
    rw [raw_right,hr,read_step,mul_sum]
    exact sum_congr rfl fun j _ => by rw [he,mul_left_comm]
  | share p ih =>
    simp only [l,r] at hp
    have := p.limits
    omega

end LogRank.Square
