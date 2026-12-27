module

public import PolygonXC.Frame

/-! At each ordered pair minimize over the endpoint lines with positive local slack. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Frame

variable {I K : Type} [LinearOrder I] [LinearOrder K]
variable (q : Frame I K) (p : Axis I) (v : K → I)

def EndAt (i : K) (a : I) : Prop := a = q.L i 2 ∨ a = q.R i 2

theorem end_mem {i : K} {a : I} (h : q.EndAt i a) : q.Has i a := by
  rcases h with rfl|rfl
  · exact q.low i
  · exact q.high i

def Scaled : Prop :=
  ∃ α : K → ℝ, (∀ i, 0 < α i) ∧
    ∀ i j a, q.EndAt i a → α i * p.d (v i) a ≤ α j * p.d (v j) a

structure Costs (C : K → K → ℝ) : Prop where
  inside : ∀ i, q.Has i (v i)
  valid : ∀ i j a, q.EndAt i a → C i j * p.d (v i) a ≤ p.d (v j) a
  endpoint : ∀ i j, ∃ a, q.EndAt i a ∧ 0 < p.d (v i) a ∧
    C i j * p.d (v i) a = p.d (v j) a

theorem make_costs (hv : ∀ i, q.Has i (v i)) : ∃ C, q.Costs p v C := by
  classical
  have choose_one (i j : K) :
      ∃ c, (∀ a, q.EndAt i a → c * p.d (v i) a ≤ p.d (v j) a) ∧
        ∃ a, q.EndAt i a ∧ 0 < p.d (v i) a ∧ c * p.d (v i) a = p.d (v j) a := by
    let A := ({q.L i 2,q.R i 2} : Finset I).filter fun a => 0 < p.d (v i) a
    have hA (a : I) : a ∈ A ↔ q.EndAt i a ∧ 0 < p.d (v i) a := by simp [A,EndAt]
    have hn : A.Nonempty := by
      by_cases e : v i = q.L i 2
      · exact ⟨_,(hA _).mpr ⟨Or.inr rfl, p.pos (e.trans_ne (q.strict i 2).ne)⟩⟩
      · exact ⟨_,(hA _).mpr ⟨Or.inl rfl, p.pos e⟩⟩
    obtain ⟨a, ha, hm⟩ := Finset.exists_min_image A
      (fun z => p.d (v j) z / p.d (v i) z) hn
    have hz := (hA a).mp ha
    refine ⟨p.d (v j) a / p.d (v i) a, ?_, a, hz.1, hz.2, div_mul_cancel₀ _ hz.2.ne'⟩
    intro b hb
    rcases (p.nn (v i) b).eq_or_lt with h|h
    · rw [← h, mul_zero]
      exact p.nn _ _
    · exact (le_div_iff₀ h).mp (hm b ((hA _).mpr ⟨hb,h⟩))
  choose C H G using choose_one
  exact ⟨C,hv,H,G⟩

variable {q p v} {C : K → K → ℝ}

namespace Costs

theorem tight (h : q.Costs p v C) (i j : K) :
    ∃ a, q.Has i a ∧ 0 < p.d (v i) a ∧ C i j * p.d (v i) a = p.d (v j) a := by
  obtain ⟨a,ha,hp,he⟩ := h.endpoint i j
  exact ⟨a,q.end_mem ha,hp,he⟩

theorem diag (h : q.Costs p v C) (i : K) : C i i = 1 := by
  obtain ⟨a,_,hp,he⟩ := h.tight i i
  exact mul_right_cancel₀ hp.ne' (he.trans (one_mul _).symm)

theorem pos (h : q.Costs p v C) (i j : K) : 0 < C i j := by
  obtain ⟨a,ha,hp,he⟩ := h.tight i j
  rcases lt_trichotomy i j with hij|rfl|hji
  · apply pos_of_mul_pos_left _ hp.le
    rw [he]
    exact p.pos (q.ordered ha (h.inside j) hij).ne'
  · rw [h.diag]
    exact zero_lt_one
  · apply pos_of_mul_pos_left _ hp.le
    rw [he]
    exact p.pos (q.ordered (h.inside j) ha hji).ne

private theorem four {r s t u a b x y : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hx : 0 ≤ x)
    (h₁ : a * r ≤ x) (h₂ : b * s ≤ y)
    (h₃ : x * y ≤ t * r * (u * s)) (hb : 0 ≤ b) : a * b ≤ t * u := by
  apply le_of_mul_le_mul_right _ (mul_pos hr hs)
  calc
    _ = (a * r) * (b * s) := by ring
    _ ≤ x * y := mul_le_mul h₁ h₂ (mul_nonneg hb hs.le) hx
    _ ≤ _ := by linarith only [h₃]

theorem up (h : q.Costs p v C) (a b c d : K) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    C a d * C b c ≤ C a c * C b d := by
  obtain ⟨r,hr,hrp,he⟩ := h.endpoint a c
  obtain ⟨s,hs,hsp,hf⟩ := h.endpoint b d
  apply four hrp hsp (p.nn _ _) (h.valid a d _ hr) (h.valid b c _ hs) _ (h.pos _ _).le
  rw [he,hf]
  exact p.crossedUp (q.ordered (q.end_mem hr) (q.end_mem hs) hab).le
    (q.ordered (q.end_mem hs) (h.inside _) hbc).le (q.ordered (h.inside _) (h.inside _) hcd).le

theorem down (h : q.Costs p v C) (a b c d : K) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    C c b * C d a ≤ C c a * C d b := by
  obtain ⟨r,hr,hrp,he⟩ := h.endpoint c a
  obtain ⟨s,hs,hsp,hf⟩ := h.endpoint d b
  apply four hrp hsp (p.nn _ _) (h.valid c b _ hr) (h.valid d a _ hs) _ (h.pos _ _).le
  rw [he,hf]
  exact p.crossedDown (q.ordered (h.inside _) (h.inside _) hab).le
    (q.ordered (h.inside _) (q.end_mem hr) hbc).le (q.ordered (q.end_mem hr) (q.end_mem hs) hcd).le

end Costs
end PolygonXC.Frame
