module

public import LogRank.LiftFailure
public import LogRank.NilBoolean

/-! The graded recovery theorem forces a later measurement on every expensive fit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

open Grade
variable {X : Type} [Fintype Z] {C : ℝ} {z : X → Z → ℝ} {x : X} {p : Key Z d → ℝ}

omit [Fintype Z] in
theorem unit_cap (a : Key Z d) : wt (fun _ => 1) a ≤ d := by
  simpa only [Nat.mul_one] using
    (grade_short (w := fun _ : Z => 1) (G := 1) (fun _ => ⟨le_rfl,le_rfl⟩) a)

omit [Fintype Z] in
theorem unit_pos (z : X → Z → ℝ) (x : X) :
    pos (fun _ => 1) d z x = positive (d := d) z x := by
  ext v
  rw [mem_positive]
  constructor
  · rintro ⟨⟨u,hu,he⟩,h⟩
    have hv : v = u := funext fun a => he a (unit_cap a)
    exact ⟨hv.symm ▸ hu,h⟩
  rintro ⟨hv,h⟩
  exact ⟨⟨v,hv,fun _ _ => rfl⟩,h⟩

theorem Miss.late (h : Miss s k C a L R ε z x p) (hk : 1 ≤ k)
    (hd : 2*k ≤ d) (hc : fee k d ≤ C) :
    ∃ t, s < t ∧ t ≤ 2*k ∧ ∃ H : Op Z d, Moment.Contractive H ∧
      (∀ i, H.col i ∈ positive z x) ∧
      ε^2*(1+Angle.mass H) < en (Square.read H (quad (-a) (damp Z d L *ᵥ p)) t) := by
  apply detected h.test
  intro hall
  have hw : Watched (fun _ => 1) d z x (quad (-a) (damp Z d L *ᵥ p)) k ε := by
    unfold Watched
    rw [unit_pos]
    exact hall
  have hl : Low (fun _ => 1) d p := fun w hw => False.elim (hw.not_ge (unit_cap w))
  have he := h.signal.trans_le h.offset

  obtain ⟨g,_,_,hg,hfee⟩ := recover (fun _ => 1) d z x
    (fun _ => ⟨le_rfl,by change 1 ≤ d; omega⟩) (by omega) hl hk hd h.norm h.at_zero h.left
    h.left_tail he h.price R h.right h.right_tail (-a)
    (by rw [abs_neg,abs_of_pos h.signal]; exact h.offset) hw
  exact (h.expensive g hg).not_ge (hfee.trans (mul_le_mul_of_nonneg_right hc he.le))

theorem Miss.vanish (h : Miss s k C a L R ε z x p)
    (hd : s+s ≤ d) (i : X) (hi : Jet.eval (z i - z x) ⬝ᵥ (damp Z d L *ᵥ p) ∈ ({0,a} : Set ℝ)) :
    Jet.eval (z i - z x) ⬝ᵥ quad (-a) (damp Z d L *ᵥ p) = 0 := by
  have hu : DegreeLE (damp Z d L *ᵥ p) s := by
    intro w hw
    rw [damp_apply,h.degree _ hw,mul_zero]
  rw [quad_eval hu hd]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with he|he <;> rw [he] <;> ring

theorem Miss.above (h : Miss s k C a L R ε z x p) (ht : s+s < t) (H : Op Z d)
    (hp : ∀ i, H.col i ∈ positive z x) :
    Square.read H (quad (-a) (damp Z d L *ᵥ p)) t = 0 := by
  have hu : DegreeLE (damp Z d L *ᵥ p) s := by
    intro w hw
    rw [damp_apply,h.degree _ hw,mul_zero]
  apply read_degree _ (fun i => ((mem_positive _ _).mp (hp i)).2)
  intro w hw
  rw [quad,Pi.add_apply,hu.concat hu w (ht.trans_le hw),Pi.smul_apply,hu w (by omega),
    smul_zero,add_zero]

theorem Miss.band (h : Miss s k C a L R ε z x p) (hk : 1 ≤ k)
    (hd : 2*k ≤ d) (hc : fee k d ≤ C) :
    ∃ t, s < t ∧ t ≤ s+s ∧ ∃ H : Op Z d, Moment.Contractive H ∧
      (∀ i, H.col i ∈ positive z x) ∧
      ε^2*(1+Angle.mass H) < en (Square.read H (quad (-a) (damp Z d L *ᵥ p)) t) := by
  obtain ⟨t,ht,_,H,hH,hp,he⟩ := h.late hk hd hc
  refine ⟨t,ht,?_,H,hH,hp,he⟩
  by_contra! hn
  rw [h.above hn H hp,en,zero_dotProduct] at he
  exact he.not_ge (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (Angle.mass_nn H)))

end LogRank.NilTest
