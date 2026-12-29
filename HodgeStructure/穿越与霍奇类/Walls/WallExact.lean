import WallRealize

noncomputable section
open PowerSeries
namespace FourTests

variable {H E p q : ℤ} {e : ℕ} {t : PS}
def reads (w : Row H) (e : ℕ) (q : Wall → ℕ) :=
  total w (fun i => (q i : ℤ)) ≤ 85*e*H

def ArcPair (w l : Row H) (E : ℤ) :=
  ∀ e : ℕ, 0 < e → (e : ℤ) ≤ E → ∀ t : PS, t.order = ↑e →
    ∀ (a : Arc) (q : Wall → ℕ), a.valid t q → reads w e q ∨ reads l e q

def Along (T : ℕ → PS) (w l : Row H) (E : ℤ) :=
  ∀ e : ℕ, 0 < e → (e : ℤ) ≤ E →
    ∀ (a : Arc) (q : Wall → ℕ), a.valid (T e) q → reads w e q ∨ reads l e q

theorem row_le (w : Row H) {g : Wall → ℕ} {h : Wall} {u v : ℤ}
    (h1 : ∀ i, (g i : ℤ) ≤ target e h u v i) (h2 : cost w h u v ≤ 0) :
    reads w e g := by
  have hs := total_le w (f := fun i => (g i : ℤ)) h1
  rw [readout] at hs
  unfold reads
  omega

theorem row_back (w : Row H) {g : Wall → ℕ} {h : Wall} {u v : ℤ}
    (h1 : ∀ i, (g i : ℤ) = target e h u v i) (h2 : reads w e g) :
    cost w h u v ≤ 0 := by
  unfold reads at h2
  rw [show (fun i => (g i : ℤ)) = target e h u v from funext h1, readout] at h2
  omega

variable {w l : Row H}

theorem arc_forward (ok : Pass w l E) : ArcPair w l E := by
  intro e _ he t ht a g hg
  obtain ⟨h,u,v,hs,hq⟩ := compress ht hg
  exact (ok h u v (hs.trans he)).imp (row_le w hq) (row_le l hq)

theorem arc_along (T : ℕ → PS) (ht : ∀ e, 0 < e → (T e).order = ↑e)
    (h : ArcPair w l E) : Along T w l E :=
  fun e h0 he => h e h0 he (T e) (ht e h0)

theorem along_back (T : ℕ → PS) (ht : ∀ e, 0 < e → (T e).order = ↑e)
    (h : Along T w l E) : Pass w l E := by
  intro j u v hs
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  by_cases hz : |u|+|v| = 0
  · have heu := abs_eq_zero.mp (show |u|=0 by omega)
    have hev := abs_eq_zero.mp (show |v|=0 by omega)
    left
    simp [cost,heu,hev]
  let e := (|u|+|v|).toNat
  have he : 0 < e := by unfold e; omega
  have hn : |u|+|v| = (e:ℤ) := by unfold e; omega
  obtain ⟨a,g,hg,hq⟩ := realize (ht e he) he j hn
  exact (h e he (by omega) a g hg).imp (row_back w hq) (row_back l hq)

theorem arc_iff : ArcPair w l E ↔ Pass w l E := by
  let T := fun n : ℕ => (X : PS)^n
  have ht : ∀ e, 0 < e → (T e).order = ↑e := fun e _ => order_X_pow e
  exact ⟨fun h => along_back T ht (arc_along T ht h),arc_forward⟩

theorem same_on_one (T : ℕ → PS) (ht : ∀ e, 0 < e → (T e).order = ↑e) :
    Along T w l E ↔ ArcPair w l E :=
  ⟨fun h => arc_forward (along_back T ht h), arc_along T ht⟩

theorem series_failure (hp : Pell p q) :
    ArcPair hp.leftRow hp.rightRow E ↔ E < p+q :=
  arc_iff.trans hp.first_failure

theorem series_bounds (he : 0 < E) :
    (∃ H : ℤ, 0 < H ∧ H ≤ 6*E ∧ ∃ w l : Row H, ArcPair w l E) ∧
    (∀ H : ℤ, 0 < H → ∀ w l : Row H, ArcPair w l E → E < 4*H) := by
  simp_rw [arc_iff]
  exact linear_bounds he

theorem series_one (w : Row H) (hh : 0 < H) : ¬ ArcPair w w 1 :=
  fun h => one_row_fails w hh (arc_iff.mp h)

theorem series_two (w l : Row H) (hh : 0 < H) : ¬ (∀ E, 0 < E → ArcPair w l E) :=
  fun h => no_permanent_pair hh w l (fun E he => arc_iff.mp (h E he))

theorem series_three (ht : t.order = ↑e) (a : Arc) (g : Wall → ℕ) (hg : a.valid t g) :
    reads row1 e g ∨ reads row2 e g ∨ reads row3 e g := by
  obtain ⟨h,u,v,_,hq⟩ := compress ht hg
  exact (permanent_three h u v).imp (row_le row1 hq) (Or.imp (row_le row2 hq) (row_le row3 hq))

end FourTests
