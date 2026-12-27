module

public import FixedXC.Scale

/-! A label uses the same generator for every possible source band. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {n t k r : ℕ} {K : ℝ} {A : Fin n → Row r} {p q : Fin r}

abbrev Grid (t k : ℕ) := Fin t × Fin k

def Bands.rows (B : Bands n t k) (A : Fin n → Row r) (x : Grid t k) := A (B.atRow x.1 x.2)

structure Label (B : Bands n t k) (A : Fin n → Row r) (K : ℝ) (p q : Fin r) where
  w : Grid t k → ℝ
  pos : ∀ i, 0 < w i
  lo : ∀ i j, i < j → ∀ l a, K * ((w (i,l) / w (j,l)) *
    B.rows A (j,l) a * env (A (B.left j)) (A (B.right j)) p q a) ≤ B.rows A (i,l) p
  hi : ∀ i j, i < j → ∀ l a, K * ((w (j,l) / w (i,l)) *
    B.rows A (i,l) a * env (A (B.right i)) (A (B.left i)) q p a) ≤ B.rows A (j,l) q

theorem exists_label (B : Bands n t k) (h : Rapid (K*K) A) (hK : 1 < K) (hpq : p < q) :
    Nonempty (Label B A K p q) := by
  let T i := A i q / A i p
  have pos (i) : 0 < T i := div_pos (h.1 _ _) (h.1 _ _)
  choose a ha hpair using fun l => staircase hK (fun i => T (B.left i))
    (fun i => T (B.atRow i l)) (fun i => T (B.right i)) (fun _ => pos _)
    (fun i => h.ratio_mono hK hpq (B.before i l))
    (fun i => h.ratio_mono hK hpq (B.after i l))
    (fun _ _ hij => h.ratio hpq (B.apart _ _ hij))
  let w (x : Grid t k) := a x.2 x.1 * B.rows A x p
  have wp (x) : 0 < w x := mul_pos (ha _ _) (h.1 _ _)
  have kp := zero_lt_one.trans hK
  have kl := one_le_mul_of_one_le_of_one_le hK.le hK.le
  refine ⟨⟨w,wp,?_,?_⟩⟩
  · intro i j hij l b
    have hb := h.between (mul_pos kp kp) (B.before j l) (B.after j l)
    have h₁ := hb.bound kl (h.1 _) (h.1 _) (h.1 _) p q b
    calc
      _ = K * (w (i,l)/w (j,l) * (env (A (B.left j)) (A (B.right j)) p q b *
          A (B.atRow j l) b)) := by unfold Bands.rows; ring
      _ ≤ K * (w (i,l)/w (j,l) * (A (B.left j) p / A (B.left j) q *
          A (B.atRow j l) q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
          (div_pos (wp _) (wp _)).le) kp.le
      _ ≤ B.rows A (i,l) p := by
        have step := (hpair l i j hij).1
        dsimp [w,Bands.rows,T] at step ⊢
        have hjp := h.1 (B.atRow j l) p
        have hip := h.1 (B.atRow i l) p
        have lp := h.1 (B.left j) p
        have lq := h.1 (B.left j) q
        have ap := ha l j
        field_simp at step ⊢
        linarith only [step]
  · intro i j hij l b
    have hb := h.between (mul_pos kp kp) (B.before i l) (B.after i l)
    have h₁ := hb.symm.bound kl (h.1 _) (h.1 _) (h.1 _) q p b
    calc
      _ = K * (w (j,l)/w (i,l) * (env (A (B.right i)) (A (B.left i)) q p b *
          A (B.atRow i l) b)) := by unfold Bands.rows; ring
      _ ≤ K * (w (j,l)/w (i,l) * (A (B.right i) q / A (B.right i) p *
          A (B.atRow i l) p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
          (div_pos (wp _) (wp _)).le) kp.le
      _ ≤ B.rows A (j,l) q := by
        have step := (hpair l i j hij).2
        dsimp [w,Bands.rows,T] at step ⊢
        have hjp := h.1 (B.atRow j l) p
        have hjq := h.1 (B.atRow j l) q
        have hip := h.1 (B.atRow i l) p
        have rp := h.1 (B.right i) p
        have rq := h.1 (B.right i) q
        have ap := ha l i
        field_simp at step ⊢
        linarith only [step]

end FixedXC
