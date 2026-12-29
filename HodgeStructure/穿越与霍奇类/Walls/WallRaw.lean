import WallMixed

open PowerSeries
noncomputable section
namespace FourTests

/-- Read all 64+7 polynomials, with no branch or minimum selected. -/
def Raw (a : Arc) (t : PS) (q : Wall → ℕ) :=
  a.starts ∧ ∀ i, (∀ (h : Wall) (x y z l : PS),
      (x=t ∨ x=a.x₁) → (y=t ∨ y=a.x₂) → (z=t ∨ z=a.x₃) → (l=t ∨ l=a.x₄) →
      (q i : ℕ∞) ≤ (a.item t h i x y z l).order) ∧
    (q i : ℕ∞) ≤ ((t^5-a.xyz)^17).order ∧ (q i : ℕ∞) ≤ (t^91).order ∧
    (q i : ℕ∞) ≤ (a.y^91).order ∧ (q i : ℕ∞) ≤ (a.x₁^91).order ∧
    (q i : ℕ∞) ≤ (a.x₂^91).order ∧ (q i : ℕ∞) ≤ (a.x₃^91).order ∧
    (q i : ℕ∞) ≤ (a.x₄^91).order

theorem raw_iff (a : Arc) (t : PS) (q : Wall → ℕ) : Raw a t q ↔ a.valid t q := by
  simp only [Raw, Arc.valid, Arc.holds, shared_iff]

def ReadsAll {H : ℤ} (w l : Row H) (E : ℤ) :=
  ∀ e : ℕ, 0 < e → (e : ℤ) ≤ E → ∀ t : PS, t.order = ↑e →
    ∀ (a : Arc) (q : Wall → ℕ), Raw a t q → reads w e q ∨ reads l e q

variable {H E p q : ℤ} {w l : Row H}

theorem all_eq : ReadsAll w l E ↔ ArcPair w l E := by
  simp only [ReadsAll, ArcPair, raw_iff]

theorem first_miss (hp : Pell p q) : ReadsAll hp.leftRow hp.rightRow E ↔ E < p + q :=
  all_eq.trans (series_failure hp)

theorem budget (he : 0 < E) :
    (∃ H : ℤ, 0 < H ∧ H ≤ 6*E ∧ ∃ w l : Row H, ReadsAll w l E) ∧
    (∀ H : ℤ, 0 < H → ∀ w l : Row H, ReadsAll w l E → E < 4*H) := by
  simp_rw [all_eq]
  exact series_bounds he

theorem rational_pair_impossible (hh : 0 < H) :
    ¬ (∀ E, 0 < E → ReadsAll w l E) :=
  fun ok => series_two w l hh (fun _ h => all_eq.mp (ok _ h))

theorem rational_three (e : ℕ) (t : PS) (ht : t.order = ↑e) (a : Arc)
    (g : Wall → ℕ) (hg : Raw a t g) :
    reads row1 e g ∨ reads row2 e g ∨ reads row3 e g :=
  series_three ht a g ((raw_iff a t g).mp hg)

theorem real_two (e : ℕ) (t : PS) (ht : t.order = ↑e) (a : Arc)
    (g : Wall → ℕ) (hg : Raw a t g) :
    mix1.apply (fun i => g i) ≤ 255*e ∨ mix2.apply (fun i => g i) ≤ 255*e :=
  series_real e ht a g ((raw_iff a t g).mp hg)

theorem real_one_impossible (w : Mix) :
    ¬ (∀ (a : Arc) (g : Wall → ℕ), Raw a X g → w.apply (fun i => g i) ≤ 255) := by
  intro ok
  have h0 : (X : PS).order = ↑(1 : ℕ) := by simp
  have he (h : Wall) (u : ℤ) (hu : |u|+|(0:ℤ)| = ↑(1:ℕ)) :
      w.apply (target 1 h u 0) ≤ 255 := by
    obtain ⟨a,g,hg,he⟩ := realize h0 (by decide) h hu
    rw [← (show (fun i => (g i:ℤ)) = target 1 h u 0 from funext he)]
    exact ok a g ((raw_iff a X g).mpr hg)
  have h1 := he .a 1 (by decide)
  have h2 := he .c (-1) (by decide)
  simp only [Mix.apply, target, payoff, ax, ay] at h1 h2
  push_cast at h1 h2
  linarith only [w.unit,h1,h2]

end FourTests
