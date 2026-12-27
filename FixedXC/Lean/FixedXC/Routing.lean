module

public import FixedXC.Receiver

/-! A routed state has one possible transmitting child in its colour class.
The table includes a correction for every possible transmitter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC.Share
open PolygonXC.Share.Dictionary

variable {X : Type} {r t k b h : ℕ} {K : ℝ}
  {U V : Fin t → Row r} {A : Fin t → X → Row r} {p q : Fin r}

def total (A : Fin t → X → Row r) (c : Row r) (v : Fin t × X) := eval (A v.1 v.2) c

def region (Y : Fin t → Prop) (R : X → Prop) (v : Fin t × X) := Y v.1 ∧ R v.2

def rate (t h : ℕ) := (t+1)*(t+1)*((1+h)*(1+h)+1)

lemma cost_active (t : ℕ) (hr : r ≤ h) (hb : 1 ≤ b) :
    Fintype.card (Fin t × Fin t × Receiver r b) ≤ rate t h * b := by
  simp only [Receiver,Fix,Calm,Atom,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_unit]
  calc
    _ = t*t*((1+r)*(1+r) + b) := by ring
    _ ≤ (t+1)*(t+1)*((1+h)*(1+h)*b + b) := by
      have ha : (1+r)*(1+r) ≤ (1+h)*(1+h)*b :=
        (Nat.mul_le_mul (Nat.add_le_add_left hr _) (Nat.add_le_add_left hr _)).trans
          (Nat.le_mul_of_pos_right _ hb)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
        (Nat.add_le_add_right ha _)
    _ = _ := by unfold rate; ring

lemma cost_idle (t : ℕ) (hr : r ≤ h) (hb : 1 ≤ b) :
    Fintype.card (Fin t × Calm r) ≤ rate t h * b := by
  simp only [Calm,Atom,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
  apply le_trans _ (Nat.le_mul_of_pos_right _ hb)
  exact Nat.mul_le_mul (le_trans (Nat.le_succ t) (Nat.le_mul_of_pos_left _ (Nat.succ_pos t)))
    (le_trans (Nat.mul_le_mul (by omega : r ≤ 1+h) (Nat.add_le_add_left hr _)) (Nat.le_succ _))

theorem WideLabel.transmit [Fintype X] [Nonempty X] (d : WideLabel U V A K p q)
    (g : Guarded U V A K) (hk : 1 < K) (hl : 4*r ≤ K*K) (hK : 2*r ≤ K)
    (hr : r ≤ h) (hb : 1 ≤ b) (T : Fin t → Tile X b) (tag : X → Fin k) (R : X → Prop) :
    ∃ D : Tile (Fin t × X) (rate t h * b),
      ∀ (a : Fin t) (c : Row r) (Y : Fin t → Prop), Major (U a) c p → Major (V a) c q →
      (∀ i, Y i → i ≠ a → Steady (U i) (V i) c) →
      (∀ i x, 0 ≤ eval (A i x) c) →
      (T a).serves tag R (fun x => eval (A a x) c) →
      D.serves (tag ∘ Prod.snd) (region Y R) (total A c) := by
  have peak' (i) := peak (T i).weight (d.w i) (T i).pos (d.pos i) tag R
  let H i := Classical.choice (peak' i)
  choose W hW using fun a i => d.receiver g hk hl hK i a T tag R H
  let V' a := byRow (W a)
  obtain ⟨E,hE⟩ := pad_exists (family V') (cost_active t hr hb)
  let v (x : Fin t × X) := (H x.1).weight x.2
  have hv (x) : 0 < v x := (H _).weight_pos (T _).pos _
  refine ⟨⟨v,hv,E⟩, fun a c Y hp hq hs hn hsrv => ?_⟩
  obtain ⟨y,hy,haux⟩ := hsrv
  refine ⟨fun l => (H a).scale l * y l,fun l => mul_nonneg ((H a).pos _).le (hy _),?_⟩
  apply hE
  apply On.member V' a
  apply on_byRow (R := Y) (S := R)
  exact fun i hi => hW a i c y haux hp hq (hs i hi) (hn i)

theorem Guarded.idle [Nonempty X] (g : Guarded U V A K) (hk : 1 < K) (hl : 4*r ≤ K*K)
    (hr : r ≤ h) (hb : 1 ≤ b) (tag : X → Fin k) (R : X → Prop) :
    ∃ D : Tile (Fin t × X) (rate t h * b), ∀ (c : Row r) (Y : Fin t → Prop),
      (∀ i, Y i → Steady (U i) (V i) c) → (∀ i x, 0 ≤ eval (A i x) c) →
      D.serves (tag ∘ Prod.snd) (region Y R) (total A c) := by
  choose W hW using g.steady hk hl
  obtain ⟨E,hE⟩ := pad_exists (byRow W) (cost_idle t hr hb)
  refine ⟨⟨fun _ => 1, fun _ => one_pos, E⟩,fun c Y hs hn => ⟨0, fun _ => le_rfl,?_⟩⟩
  apply hE
  apply on_byRow (R := Y) (S := R)
  intro i hi
  exact (On.of_rep (calm_full (hW i) c (hs i hi) (hn i)) R).congr (by simp [total])

end FixedXC.Power
