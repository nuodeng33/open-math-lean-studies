module

public import FixedXC.WideLabel
public import FixedXC.Signal
public import FixedXC.Region

/-! A stable band has a fixed dictionary even with one deduction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC.Share
open PolygonXC.Share.Dictionary

variable {X : Type} {r t : ℕ} {K : ℝ} {U V : Fin t → Row r} {A : Fin t → X → Row r}

def Steady (u v c : Row r) := ∃ p, Major u c p ∧ Major v c p

abbrev Calm (r : ℕ) := Fin r × Atom r

theorem Guarded.steady [Nonempty X] (g : Guarded U V A K) (hk : 1 < K) (hl : 4*r ≤ K*K)
    (i : Fin t) :
    ∃ D : Dictionary X (Calm r), ∀ c d : Row r, Steady (U i) (V i) c →
      (∀ j, d j ≤ |c j|/2) → (∀ x, 0 ≤ eval (A i x) c) →
      D.Represents (fun x => eval (A i x) c - eval (A i x) d) := by
  have kp := zero_lt_one.trans hk
  have hpos := mul_pos kp kp
  have small (p x) : ∑ j, A i x j * rest (U i) (V i) p j ≤ A i x p / 4 :=
    (g.between i x).small hpos hl (g.left _) (g.pos _ _) p
  have hkept (p x) : 0 ≤ kept (A i x) (U i) (V i) p := by
    unfold kept
    linarith only [small p x]
  let E p := cone (fun x => kept (A i x) (U i) (V i) p) (A i)
    (hkept p) (fun x j => (g.pos i x j).le)
  refine ⟨family E,fun c d hs hd hn => ?_⟩
  obtain ⟨p,hp,hq⟩ := hs
  obtain ⟨x⟩ := ‹Nonempty X›
  have hc := major_nonneg (g.left _) (g.right _) (g.pos i x) hp hq (small p x) (hn x)
  exact represents_family E p (cone_rep _ hc (pay_nonneg (g.left _) (g.right _) hp hq hc hd)
    (fun y => stable_identity (A i y) (U i) (V i) c d p))

lemma calm_full {D : Dictionary X (Calm r)} {i : Fin t}
    (hh : ∀ c d : Row r, Steady (U i) (V i) c →
      (∀ j, d j ≤ |c j|/2) → (∀ x, 0 ≤ eval (A i x) c) →
      D.Represents (fun x => eval (A i x) c - eval (A i x) d)) (c : Row r)
    (hs : Steady (U i) (V i) c) (hn : ∀ x, 0 ≤ eval (A i x) c) :
    D.Represents (fun x => eval (A i x) c) := by
  have h := hh c 0 hs (fun j => (div_nonneg (abs_nonneg (c j)) (by norm_num : (0:ℝ) ≤ 2))) hn
  simpa [eval] using h

/-- The signed test on the recipient can pay for copying a nonnegative
multiple of a source row. Neither dictionary depends on the test. -/
theorem Guarded.reduce [Nonempty X] (g : Guarded U V A K) (hk : 1 < K) (hl : 4*r ≤ K*K)
    (hK : 2*r ≤ K) (i : Fin t) (p q : Fin r) (u v : Row r)
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (Z : X → Row r) (hz : ∀ x j, 0 ≤ Z x j)
    (hcap : ∀ x j, K * (Z x j * env u v p q j) ≤ A i x p) :
    ∃ D : Dictionary X (Calm r ⊕ Atom r), ∀ c : Row r, Major u c p → Major v c q →
      Steady (U i) (V i) c → (∀ x, 0 ≤ eval (A i x) c) →
      D.Represents (fun x => eval (A i x) c - eval (Z x) c) := by
  obtain ⟨D,hD⟩ := g.steady hk hl i
  have kp := zero_lt_one.trans hk
  obtain ⟨E,hE⟩ := correction Z (fun x => A i x p) hz u v hu hv p q kp hcap
  refine ⟨D.join E,fun c hp hq hs hn => ?_⟩
  let d (j : Fin r) := if j = p then reserve K r * |c p| else 0
  have hd (j : Fin r) : d j ≤ |c j| / 2 := by
    unfold d
    split
    · next he =>
      rw [he]
      unfold reserve
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hK (abs_nonneg (c p))]
    · positivity
  have he (x) : eval (A i x) d = reserve K r * |c p| * A i x p := by
    simp [eval,d,mul_ite,mul_comm]
  have eq : (fun x => eval (A i x) c - eval (Z x) c) =
      (fun x => eval (A i x) c - eval (A i x) d) +
      (fun x => reserve K r * |c p| * A i x p - eval (Z x) c) := by
    funext x
    simp only [Pi.add_apply,he]
    ring
  rw [eq]
  exact (hD c d hs hd hn).join_add (hE c hp hq)

end FixedXC.Power
