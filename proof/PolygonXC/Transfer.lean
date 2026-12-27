module

public import PolygonXC.Costs

/-! Transfer the geometric estimates to the minimizing endpoint ratios.
For the dual, the denominator at a vertex comes from the incoming comparison. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Frame

variable {I K : Type} [LinearOrder I] [LinearOrder K]
variable {q : Frame I K} {p : Axis I} {C : K → K → ℝ} {W : K → ℝ} {v : K → I}

theorem Law.price (h : q.Law p W)
    (hs : ∀ i j, ∃ a b, q.Has i a ∧ q.Has j b ∧ p.d b a ≤ C i j * q.cap p i)
    (hj : ∀ i j l, ∃ a b c e,
      q.Has i a ∧ q.Has j b ∧ q.Has j c ∧ q.Has l e ∧ 0 < p.d b c ∧
      p.d b a * p.d e c ≤ C i j * C j l * q.cap p i * p.d b c) :
    Price C := by
  refine ⟨W,h.pos,?_,?_,?_⟩
  · intro i t j hit htj
    obtain ⟨a,b,ha,hb,hle⟩ := hs i j
    apply le_of_mul_le_mul_right _ (q.cap_pos p i)
    exact (h.up hit htj ha hb).trans ((mul_le_mul_of_nonneg_right hle
      (h.pos i).le).trans_eq (by ring))
  · intro l t k hlt htk
    obtain ⟨a,b,ha,hb,hle⟩ := hs k l
    apply le_of_mul_le_mul_right _ (q.cap_pos p k)
    exact (h.down hlt htk ha hb).trans ((mul_le_mul_of_nonneg_right hle
      (h.pos k).le).trans_eq (by ring))
  · intro i j l hij hlj
    obtain ⟨a,b,c,e,ha,hb,hc,he,hp,hle⟩ := hj i j l
    apply le_of_mul_le_mul_right _ (q.cap_pos p i)
    apply le_of_mul_le_mul_right _ hp
    exact (h.join (le_max_left i l) (le_max_right i l) (max_lt hij hlj) ha hb hc he).trans
      ((mul_le_mul_of_nonneg_right hle (h.pos i).le).trans_eq (by ring))

theorem Costs.upper (h : q.Costs p v C) {i j : K} {a : I} (ha : q.Has i a)
    (e : C i j * p.d (v i) a = p.d (v j) a) :
    p.d (v j) a ≤ C i j * q.cap p i := by
  rw [← e]
  exact mul_le_mul_of_nonneg_left (q.local_le p (h.inside _) ha) (h.pos i j).le

theorem Costs.price (h : q.Costs p v C) (hW : q.Law p W) : Price C := by
  apply hW.price
  · intro i j
    obtain ⟨a,ha,_,he⟩ := h.tight i j
    exact ⟨a,v j,ha,h.inside _,h.upper ha he⟩
  · intro i j l
    obtain ⟨a,ha,_,h₁⟩ := h.tight i j
    obtain ⟨c,hc,hj,h₂⟩ := h.tight j l
    refine ⟨a,v j,c,v l,ha,h.inside _,hc,h.inside _,hj,?_⟩
    exact (mul_le_mul_of_nonneg_right (h.upper ha h₁) (p.nn _ _)).trans_eq
      (by rw [← h₂]; ring)

theorem Costs.reverse_price (h : q.Costs p v C) {W' : Kᵒᵈ → ℝ}
    (hW : q.rev.Law p.dual W') : Price (reverseCost C (q.cap p)) := by
  have dp (a b : I) : p.dual.d a b = p.d b a := p.dual_d a b
  apply hW.price
  · intro i j
    obtain ⟨a,ha,_,he⟩ := h.tight j i
    refine ⟨v i,a,(q.rev_has _ _).mpr (h.inside _),(q.rev_has _ _).mpr ha,?_⟩
    rw [dp, dual_cap, reverseCost, div_mul_cancel₀ _ (q.cap_pos p i).ne']
    exact h.upper ha he
  · intro i j l
    obtain ⟨a,ha,hj,h₁⟩ := h.tight j i
    obtain ⟨c,hc,_,h₂⟩ := h.tight l j
    refine ⟨v i,a,v j,c,(q.rev_has _ _).mpr (h.inside _),(q.rev_has _ _).mpr ha,
      (q.rev_has _ _).mpr (h.inside _),(q.rev_has _ _).mpr hc,?_,?_⟩
    · rw [dp]
      exact hj
    simp only [dp, dual_cap, reverseCost]
    apply (mul_le_mul_of_nonneg_left (h.upper hc h₂) (p.nn (v i) a)).trans_eq
    rw [← h₁]
    have hi := q.cap_pos p i
    have hj' := q.cap_pos p j
    field_simp

end PolygonXC.Frame
