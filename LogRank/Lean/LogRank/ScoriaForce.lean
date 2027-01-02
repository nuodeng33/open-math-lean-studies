module

public import LogRank.ScoriaWindow

/-! The obstruction occurs on the same selected slab before the terminal regime, for any finite grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

variable {J : ℝ}

theorem Window.positive_J (w : Window K d h j N J ρ ε δ b κ₀ κ₁) : 1 ≤ J :=
  (by norm_num : (1:ℝ) ≤ 10000000).trans w.large

theorem Window.observation (w : Window K d h j N J ρ ε δ b κ₀ κ₁)
    (hr : Virga.Run K d ρ ε δ α f u P N₀ j e b κ₀ κ₁ times old F z a)
    (ht : t ∈ Icc 0 (bandTime (N+1))) (ht' : t ≤ 3/2*J) :
    discount (Marble.φ J) t *
      sqMean h (signal u (slab atom z a) κ₀ κ₁ α N (concat f f) t) ≤ threshold J ^ 4 / 6 := by
  have he := Marble.tail w.positive_J w.horizon.1 ht'
  have hx := hr.observe N t ht.2 he
  apply (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans
  exact (Marble.observer_sharp w.positive w.logK w.large w.degree w.original
    w.precision.1 w.precision.2 w.cutoff.1 w.cutoff.2 w.angle.1 w.angle.2 w.amp.1
    w.amp.2 w.first.1 w.first.2 w.second w.index w.horizon.1 ht.1 ht').trans (sixth w.large)

theorem force (w : Window K d h j N J ρ ε δ b κ₀ κ₁)
    (hr : Virga.Run K d ρ ε δ α f u P N₀ j e b κ₀ κ₁ times old F z a)
    (hs : Scale h m α c η) (he : η ≤ 1/1000) (hf : DegreeLE f k) (hk : k+k = h)
    (hz : f (Jet.empty Z h) = 0) (hg : en (dilate ((h:ℝ)*α) f) ≤ 1)
    (hx : central u)
    (hm : κ₀^2 * Angle.mass (kernel u) ≤ 1) (hn : κ₁^2 * (b^2*8) ≤ 1)
    {p : ℕ} (hu : 1 ≤ (16:ℝ)^l * κ₀) (hn' : p+l ≤ N)
    (hv : charge h l p (threshold J) < |f ⬝ᵥ u|) :
    ∃ t, t < 3/2*J ∧
      Excess u (slab atom z a) κ₀ κ₁ α N f (Marble.φ J) c t (threshold J) := by
  have hJ := zero_le_one.trans w.positive_J
  have h₁ : 0 < κ₁ := by rw [w.second]; exact exp_pos _
  obtain ⟨t,ht,hv',hy⟩ := find hr hs hf hk hz hg hx w.first.1 h₁ hm hn
    (Marble.upperSlope _ _) (Marble.continuous _).continuousOn (Marble.zero hJ).le
    hu hn' (exp_pos _).le hv
  have ha := early_peak w.large w.degree he hs.upper w.horizon.2 ht.range hy
  have ht' : t < bandTime (N+1) := by linarith only [ha,hJ,w.horizon.1]
  exact ⟨t,ha,deficit ht ht' hv' (w.observation hr ht.range ha.le)⟩

end LogRank.Scoria
