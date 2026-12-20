module

public import IntervalNet

@[expose] public section

/-! The finite oracle uses no real-valued test. At precision n all its
arithmetic is rational. Unresolved training gates prevent propagation;
neither unresolved probes nor training ties are assigned an answer. -/
open Filter MeasureTheory Set
open scoped NNReal
namespace MAIS.CoinLine.Cert
open Box
variable {m L : ℕ} {η : ℝ} {S : Net m} {B : State m} {U : ℕ → State m}
  {T : ℕ → Net m} {b : Bool} {v : ℝ≥0}

def test (L : ℕ) (b : Bool) (B : State m) : Bool :=
  if b then decide (0 < (fBox B (proxy L)).l)
  else decide ((∀ j (i : Fin L), (gBox (B j) (data i)).r < 0) ∧
    ((fBox B (proxy L)).r < 0 ∨ ∀ j, (gBox (B j) (proxy L)).r < 0))

def certify (L : ℕ) (b : Bool) (n : ℕ) (H : Box) : ℕ → State m → Bool
  | 0,B => test L b B
  | t+1,B => test L b B || (clear L B && certify L b n H t (advance n H B (chosen L B)))

theorem test_sound (h : HoldsNet B S) (ht : test L b B = true) : result L b S := by
  have hp : (fBox B (proxy L)).Holds (f S (probe L)) := by
    simpa using h.out (proxy L)
  cases b
  · simp only [test,Bool.false_eq_true,if_false,decide_eq_true_eq] at ht
    refine show reject L S from ⟨?_,ht.2.imp hp.neg ?_⟩
    · intro j i
      simpa only [z,data_real] using (h.gate j (data i)).neg (ht.1 j i)
    · intro hg j
      simpa only [probe_real] using (h.gate j (proxy L)).neg (hg j)
  · exact hp.pos (by simpa [test] using ht)

theorem test_eventual (h : NarrowsNet U S) (hr : result L b S) :
    ∀ᶠ n in atTop, test L b (U n) = true := by
  have hp : Narrows (fun n => fBox (U n) (proxy L)) (f S (probe L)) := by
    simpa using h.out (proxy L)
  cases b
  · change reject L S at hr
    simp only [test,Bool.false_eq_true,if_false,decide_eq_true_eq]
    apply Eventually.and
    · refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
      exact (h.gate j (data i)).neg (by simpa only [data_real, z] using hr.1 j i)
    · rcases hr.2 with hl|hl
      · exact (hp.neg hl).mono fun _ he => Or.inl he
      · have hz : ∀ᶠ n in atTop, ∀ j, (gBox (U n j) (proxy L)).r < 0 :=
          eventually_all.mpr fun j => (h.gate j (proxy L)).neg (by simpa using hl j)
        exact hz.mono fun _ he => Or.inr he
  · simpa only [test,if_true,decide_eq_true_eq] using hp.pos hr

theorem certify_sound_aux (hT : Traj L η T) {n : ℕ} {H : Box} (hh : H.Holds η)
    {t : ℕ} (h : HoldsNet B (T 0)) (hc : certify L b n H t B = true) :
    ∃ k, result L b (T k) := by
  induction t generalizing T B with
  | zero => exact ⟨0,test_sound h hc⟩
  | succ t ih =>
    rw [certify,Bool.or_eq_true,Bool.and_eq_true] at hc
    rcases hc with ht|⟨hclear,hc⟩
    · exact ⟨0,test_sound h ht⟩
    rw [h.chosen hclear] at hc
    have hn : HoldsNet (advance n H B (pattern L (T 0))) (T (1+0)) := by
      rw [Nat.add_zero, show T 1 = step L η (T 0) from hT 0]
      exact h.advance hh _ _
    obtain ⟨k,hk⟩ := ih (hT.tail 1) hn hc
    exact ⟨1+k,hk⟩

theorem certify_sound (hη : 0 < η) {n t : ℕ} {H : Box} (hh : H.Holds η)
    (h : HoldsNet B S) (hc : certify L b n H t B = true) :
    S ∈ outcome m L η b := by
  obtain ⟨k,hk⟩ := certify_sound_aux (run_traj L η S) hh h hc
  exact result_sound hη hk

theorem certify_eventual_aux (hT : Traj L η T) (htie : ∀ n j (i : Fin L), z (T n j).2 i ≠ 0)
    {H : ℕ → Box} (hh : Narrows H η) (hH : ∀ n, (H n).Holds η)
    (h : NarrowsNet U (T 0)) (hu : ∀ᶠ n in atTop, HoldsNet (U n) (T 0))
    {k : ℕ} (hk : result L b (T k)) :
    ∀ᶠ n in atTop, ∀ t ≥ k, certify L b n (H n) t (U n) = true := by
  induction k generalizing T U with
  | zero =>
    filter_upwards [test_eventual h hk] with n hn
    intro t _
    cases t <;> simp [certify,hn]
  | succ k ih =>
    let V (n) := advance n (H n) (U n) (pattern L (T 0))
    have hv : NarrowsNet V (T (1+0)) := by
      rw [Nat.add_zero,show T 1 = step L η (T 0) from hT 0]
      exact h.advance hh L
    have hv' : ∀ᶠ n in atTop, HoldsNet (V n) (T (1+0)) := by
      rw [Nat.add_zero,show T 1 = step L η (T 0) from hT 0]
      exact hu.mono fun n hn => hn.advance (hH n) n L
    have hi := ih (hT.tail 1) (fun n => htie (1+n)) hv hv' (by simpa [Nat.add_comm] using hk)
    filter_upwards [hi,hu,h.clear (htie 0)] with n hn h0 hn'
    rintro (_ | t) ht
    · omega
    · rw [certify,h0.chosen hn',hn',hn t (by omega)]
      simp

theorem certify_eventual (hη : 0 < η) (hv : v ≠ 0) (m L : ℕ) (b : Bool)
    {H : ℕ → Box} (hh : Narrows H η) (hH : ∀ n, (H n).Holds η) :
    ∀ᵐ S ∂Mixed.initial m v, S ∈ outcome m L η b →
      ∀ U, NarrowsNet U S → (∀ᶠ n in atTop, HoldsNet (U n) S) →
        ∀ᶠ n in atTop, certify L b n (H n) n (U n) = true := by
  filter_upwards [strict_finite_test m L hv hη] with S hs
  intro ho U hu hv'
  obtain ⟨k,hk⟩ := hs.2 b ho
  have h := certify_eventual_aux (run_traj L η S) hs.1 hh hH hu hv' hk
  filter_upwards [h,eventually_ge_atTop k] with n hn hg
  exact hn n hg

#print axioms certify_sound
#print axioms certify_eventual
end MAIS.CoinLine.Cert
