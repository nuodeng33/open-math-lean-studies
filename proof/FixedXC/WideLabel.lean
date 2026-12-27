module

public import FixedXC.UniversalScale
public import FixedXC.Masks

/-! A label can be sent from any row in a changing band to any row
of a different band. No rapid separation inside a band is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

variable {X : Type} {t r : ℕ} {K : ℝ}
  {A : Fin t → X → Row r} {U V : Fin t → Row r} {p q : Fin r}

structure WideLabel (U V : Fin t → Row r) (A : Fin t → X → Row r) (K : ℝ)
    (p q : Fin r) where
  w : Fin t → X → ℝ
  pos : ∀ i x, 0 < w i x
  lo : ∀ i j, i < j → ∀ x y a, K * ((w i x / w j y) *
    A j y a * env (U j) (V j) p q a) ≤ A i x p
  hi : ∀ i j, i < j → ∀ x y a, K * ((w j y / w i x) *
    A i x a * env (V i) (U i) q p a) ≤ A j y q

/-- Each band has one common pair of guards for all its rows. Only the
guards must come from one rapid sequence. -/
structure Guarded (U V : Fin t → Row r) (A : Fin t → X → Row r) (K : ℝ) : Prop where
  left : ∀ i a, 0 < U i a
  right : ∀ i a, 0 < V i a
  pos : ∀ i x a, 0 < A i x a
  between : ∀ i x, Between (K*K) (U i) (V i) (A i x)
  endpoints : ∃ (n : ℕ) (B : Bands n t 1) (F : Fin n → Row r),
    Rapid (K*K) F ∧ (∀ i, F (B.left i) = U i) ∧ (∀ i, F (B.right i) = V i)
  lower : ∀ p q, p < q → ∀ i x, U i q / U i p ≤ A i x q / A i x p
  upper : ∀ p q, p < q → ∀ i x, A i x q / A i x p ≤ V i q / V i p
  buffer : ∀ p q, p < q → Buffered K (fun i => U i q / U i p) (fun i => V i q / V i p)

theorem Guarded.majors (g : Guarded U V A K) (hK : 1 < K) (hr : 0 < r) (c : Row r) :
    ∃ p q : Fin t → Fin r, (∀ i, Major (U i) c (p i)) ∧
      (∀ i, Major (V i) c (q i)) ∧ (∀ i, p i ≤ q i) ∧
      (Finset.univ.filter (fun i => p i < q i)).card ≤ r := by
  obtain ⟨n,B,F,h,hU,hV⟩ := g.endpoints
  obtain ⟨f,hf,hu⟩ := h.majors (one_lt_mul_of_lt_of_le hK hK.le) hr c
  refine ⟨fun i => f (B.left i),fun i => f (B.right i),fun i => ?_,fun i => ?_,
    fun i => hf (B.span i).le,Masks.changes B hf⟩
  · rw [← hU]
    exact hu _
  · rw [← hV]
    exact hu _

/-- The two inequalities use weights chosen before the test is known. -/
theorem Guarded.wide (g : Guarded U V A K) (hK : 1 < K) (hpq : p < q) :
    Nonempty (WideLabel U V A K p q) := by
  have hr (i) : U i q / U i p ≤ V i q / V i p := by
    obtain ⟨n,B,F,h,hU,hV⟩ := g.endpoints
    rw [← hU,← hV]
    exact h.ratio_mono hK hpq (B.span i)
  obtain ⟨a,ap,step⟩ := universal_staircase hK (fun i => U i q / U i p)
    (fun i => V i q / V i p) (fun i x => A i x q / A i x p)
    (fun _ => div_pos (g.left _ _) (g.left _ _)) hr
    (g.lower p q hpq) (g.upper p q hpq) (g.buffer p q hpq)
  let w i x := a i x * A i x p
  have wp (i x) : 0 < w i x := mul_pos (ap i x) (g.pos _ _ _)
  have kp := zero_lt_one.trans hK
  have kl := one_le_mul_of_one_le_of_one_le hK.le hK.le
  refine ⟨⟨w,wp,?_,?_⟩⟩
  · intro i j hij x y b
    have h₁ := (g.between j y).bound kl (g.left j) (g.right j) (g.pos j y) p q b
    calc
      _ = K * (w i x / w j y * (env (U j) (V j) p q b * A j y b)) := by ring
      _ ≤ K * (w i x / w j y * (U j p / U j q * A j y q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
          (div_pos (wp _ _) (wp _ _)).le) kp.le
      _ ≤ A i x p := by
        have h := (step i j hij x y).1
        dsimp [w] at h ⊢
        have hjp := g.pos j y p
        have hip := g.pos i x p
        have lp := g.left j p
        have lq := g.left j q
        have ay := ap j y
        field_simp at h ⊢
        linarith only [h]
  · intro i j hij x y b
    have h₁ := (g.between i x).symm.bound kl (g.right i) (g.left i) (g.pos i x) q p b
    calc
      _ = K * (w j y / w i x * (env (V i) (U i) q p b * A i x b)) := by ring
      _ ≤ K * (w j y / w i x * (V i q / V i p * A i x p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
          (div_pos (wp _ _) (wp _ _)).le) kp.le
      _ ≤ A j y q := by
        have h := (step i j hij x y).2
        dsimp [w] at h ⊢
        have hjp := g.pos j y p
        have hjq := g.pos j y q
        have hip := g.pos i x p
        have rp := g.right i p
        have rq := g.right i q
        have ax := ap i x
        field_simp at h ⊢
        linarith only [h]

end FixedXC.Power
