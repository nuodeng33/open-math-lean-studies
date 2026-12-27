module

public import FixedXC.Plucker
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin

/-!
Three-dimensional lists in homogeneous order. Every nonnegative linear
test on the homogenized rows splits into two nonnegative ones, one
vanishing at each end.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Spatial

variable {n : ℕ}
abbrev Form := Row 4 →ₗ[ℝ] ℝ

def mat (a b c d : Row 4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a,b,c,d]
def det4 (a b c d : Row 4) : ℝ := (mat a b c d).det

def Ordered (P : Fin n → Row 4) (σ : ℝ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → 0 < σ * det4 (P a) (P b) (P c) (P d)

private theorem swap₁ (a b c d : Row 4) : det4 b a c d = -det4 a b c d := by
  have he : mat b a c d = (mat a b c d).submatrix (Equiv.swap 0 1) id := by
    ext i j
    fin_cases i <;> rfl
  unfold det4
  rw [he, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  simp

private theorem swap₂ (a b c d : Row 4) : det4 a c b d = -det4 a b c d := by
  have he : mat a c b d = (mat a b c d).submatrix (Equiv.swap 1 2) id := by
    ext i j
    fin_cases i <;> rfl
  unfold det4
  rw [he, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
  simp

private theorem swap₃ (a b c d : Row 4) : det4 a b d c = -det4 a b c d := by
  have he : mat a b d c = (mat a b c d).submatrix (Equiv.swap 2 3) id := by
    ext i j
    fin_cases i <;> rfl
  unfold det4
  rw [he, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  simp

private theorem last_update (a b c d x : Row 4) :
    (mat a b c d).updateRow 3 x = mat a b c x := by
  ext i j
  fin_cases i <;> simp [mat, Matrix.updateRow_apply]

private theorem first_update (a b c d x : Row 4) :
    (mat a b c d).updateRow 0 x = mat x b c d := by
  ext i j
  fin_cases i <;> simp [mat, Matrix.updateRow_apply]

private theorem interior {a b c d e : Row 4} (f : Form) {σ : ℝ}
    (h₁ : 0 < σ * det4 a b d e) (h₂ : 0 < σ * det4 b c d e)
    (h₃ : 0 < σ * det4 a b c d) (ha : 0 < f a)
    (hb : f b = 0) (hc : 0 ≤ f c) (hd : f d = 0) (he : 0 < f e) : False := by
  have h := cramer_evaluation (mat a b d e) c f
  rw [Fin.sum_univ_four, first_update, last_update] at h
  have h0 : mat a b d e 0 = a := rfl
  have h1 : mat a b d e 1 = b := rfl
  have h2 : mat a b d e 2 = d := rfl
  have h3 : mat a b d e 3 = e := rfl
  rw [h0, h1, h2, h3, hb, hd, mul_zero, mul_zero, add_zero, add_zero] at h
  change det4 a b d e * f c = det4 c b d e * f a + det4 a b d c * f e at h
  rw [swap₁ b c d e, swap₃ a b c d] at h
  linarith only [mul_nonneg h₁.le hc, mul_pos h₂ ha, mul_pos h₃ he, congrArg (σ * ·) h]


variable {P : Fin n → Row 4} {σ : ℝ} {l u : Fin n}

private theorem adjacent (hP : Ordered P σ) (hl : l.val = 0) (hu : u.val + 1 = n)
    (hn : 4 ≤ n) (f : Form) (hf : ∀ i, 0 ≤ f (P i))
    (ha : 0 < f (P l)) (he : 0 < f (P u)) :
    ∃ p q : Fin n, l < p ∧ p.val+1 = q.val ∧ q < u ∧
      ∀ i, f (P i) = 0 → i = p ∨ i = q := by
  let S := Finset.univ.filter (fun i ↦ f (P i) = 0)
  have hmid (i) (hi : i ∈ S) : l < i ∧ i < u := by
    have ht := (Finset.mem_filter.mp hi).2
    have hil : i ≠ l := by rintro rfl; exact ha.ne' ht
    have hiu : i ≠ u := by rintro rfl; exact he.ne' ht
    omega
  by_cases hs : S.Nonempty
  · let b := S.min' hs
    have hb : b ∈ S := S.min'_mem hs
    obtain ⟨hlb,hbu⟩ := hmid b hb
    have near (i : Fin n) (hi : f (P i) = 0) : b ≤ i ∧ i.val ≤ b.val+1 := by
      have hS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      refine ⟨S.min'_le i hS, ?_⟩
      by_contra! hlt
      let c : Fin n := ⟨b.val+1, by omega⟩
      have hbc : b < c := Nat.lt_succ_self _
      have hci : c < i := hlt
      have hiu := (hmid i hS).2
      exact interior f (hP l b i u hlb (hbc.trans hci) hiu) (hP b c i u hbc hci hiu)
        (hP l b c i hlb hbc hci) ha (Finset.mem_filter.mp hb).2 (hf c) hi he
    by_cases hx : b.val + 1 < u.val
    · refine ⟨b,⟨b.val+1,by omega⟩,hlb,rfl,hx,fun i hi ↦ ?_⟩
      have := near i hi
      rw [Fin.ext_iff, Fin.ext_iff]
      change i.val = b.val ∨ i.val = b.val + 1
      omega
    · refine ⟨⟨b.val-1,by omega⟩,b,by change l.val < b.val-1; omega,by change b.val-1+1=b.val; omega,hbu,fun i hi ↦ ?_⟩
      have := near i hi
      have := hmid i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      omega
  · refine ⟨⟨1,by omega⟩,⟨2,by omega⟩,by change l.val < 1; omega,rfl,by change 2 < u.val; omega,fun i hi ↦ ?_⟩
    exact (hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩).elim

private theorem ray (hP : Ordered P σ) (hl : l.val = 0) {p q : Fin n}
    (hlp : l < p) (hpq : p.val+1 = q.val) (hqu : q < u) :
    ∃ g : Form, g (P l) = 0 ∧ g (P p) = 0 ∧ g (P q) = 0 ∧
      (∀ i, 0 ≤ g (P i)) ∧ 0 < g (P u) := by
  let A := mat (P l) (P p) (P q) 0
  let g := σ • rowForm A 3
  have z (i : Fin 4) (hi : i ≠ 3) : g (A i) = 0 := by
    change σ * (A.updateRow 3 (A i)).det = 0
    rw [Matrix.det_updateRow_eq_zero hi,mul_zero]
  have z₀ : g (P l) = 0 := z 0 (by decide)
  have z₁ : g (P p) = 0 := z 1 (by decide)
  have z₂ : g (P q) = 0 := z 2 (by decide)
  have hdet (i) : g (P i) = σ * det4 (P l) (P p) (P q) (P i) := by
    change σ * ((mat (P l) (P p) (P q) 0).updateRow 3 (P i)).det = _
    rw [last_update]; rfl
  have hlt : p < q := by omega
  refine ⟨g,z₀,z₁,z₂,fun i ↦ ?_,(hdet u).symm ▸ hP l p q u hlp hlt hqu⟩
  rcases lt_trichotomy i p with hip|rfl|hpi
  · by_cases hi : i = l
    · exact le_of_eq (hi.symm ▸ z₀.symm)
    rw [hdet, swap₃ (P l) (P p) (P i) (P q), swap₂ (P l) (P i) (P p) (P q), neg_neg]
    exact (hP l i p q (by omega) hip hlt).le
  · exact z₁.ge
  · by_cases hi : i = q
    · exact le_of_eq (hi.symm ▸ z₂.symm)
    rw [hdet]
    exact (hP l p q i hlp hlt (by omega)).le


/-- A nonnegative linear test splits at the two endpoint rows. -/
theorem split_ends (hP : Ordered P σ) (hl : l.val = 0) (hu : u.val + 1 = n)
    (hn : 4 ≤ n) (f : Form) (hf : ∀ i, 0 ≤ f (P i)) :
    ∃ g h : Form, g (P l) = 0 ∧ h (P u) = 0 ∧
      (∀ i, 0 ≤ g (P i)) ∧ (∀ i, 0 ≤ h (P i)) ∧ f = g + h := by
  classical
  let supp (z : Form) := Finset.univ.filter (fun i ↦ 0 < z (P i))
  generalize hk : (supp f).card = k
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    by_cases zl : f (P l) = 0
    · exact ⟨f,0,zl,rfl,hf,fun _ ↦ le_rfl,(add_zero _).symm⟩
    by_cases zu : f (P u) = 0
    · exact ⟨0,f,rfl,zu,fun _ ↦ le_rfl,hf,(zero_add _).symm⟩
    obtain ⟨p,q,hlp,hpq,hqu,hz⟩ := adjacent hP hl hu hn f hf
      (lt_of_le_of_ne (hf l) (Ne.symm zl)) (lt_of_le_of_ne (hf u) (Ne.symm zu))
    obtain ⟨g,gl,gp,gq,gn,gu⟩ := ray hP hl hlp hpq hqu
    have non : (supp g).Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ u,gu⟩⟩
    obtain ⟨a,ha,hmin⟩ := (supp g).exists_min_image (fun i ↦ f (P i) / g (P i)) non
    have ga := (Finset.mem_filter.mp ha).2
    let c := f (P a) / g (P a)
    have hc := div_nonneg (hf a) ga.le
    let F := f - c • g
    have hF (i) : 0 ≤ F (P i) := by
      change 0 ≤ f (P i) - c * g (P i)
      apply sub_nonneg.mpr
      rcases (gn i).eq_or_lt with hi|hi
      · simpa only [← hi, mul_zero] using hf i
      exact (le_div_iff₀ hi).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    have dec : supp F ⊂ supp f := by
      constructor
      · intro i hi
        have hp := (Finset.mem_filter.mp hi).2
        change 0 < f (P i) - c * g (P i) at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mul_nonneg hc (gn i)).trans_lt
          (sub_pos.mp hp)⟩
      · intro hsub
        have fa : 0 < f (P a) := by
          refine lt_of_le_of_ne (hf a) ?_
          intro h
          rcases hz a h.symm with rfl|rfl
          · exact ga.ne' gp
          · exact ga.ne' gq
        have hp := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, fa⟩))).2
        change 0 < f (P a) - f (P a) / g (P a) * g (P a) at hp
        rw [div_mul_cancel₀ _ ga.ne', sub_self] at hp
        exact (lt_irrefl _ hp)
    obtain ⟨v,w,hv,hw,hvn,hwn,he⟩ := ih (supp F).card
      ((Finset.card_lt_card dec).trans_eq hk) F hF rfl
    refine ⟨v+c • g,w,by simp [gl,hv],hw,fun i ↦ add_nonneg (hvn _) (mul_nonneg hc (gn i)),hwn,?_⟩
    rw [add_right_comm,← he]
    exact (sub_add_cancel _ _).symm

end FixedXC.Spatial
