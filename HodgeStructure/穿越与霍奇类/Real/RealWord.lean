import RealRecover
import WindowWord

open LogRank LogRank.Jet
open scoped Classical
noncomputable section
namespace OrderWindow
namespace Word

variable {X Z : Type} {d : ℕ} {z : X → Z → ℝ} {x : X}

/-- Irregular sampling of anchored words, always inside the degree limit. -/
theorem recover_sampled {v u : Key Z d → ℝ} (hv : v ∈ space z x) (hu : u ∈ space z x)
    (w a : List Z) (s : Finset ℝ) (h0 : 0 ∉ s)
    (hs : ∀ i, freq z x a i ≠ 0 → freq z x a i ∈ s)
    (T : Finset ℕ) (hcT : T.card = s.card)
    (hts : Alternates T ∨ ∀ x ∈ s, 0 < x) (hb : ∀ j ∈ T, 0 < j)
    (hlen : ∀ j ∈ T, w.length+j*a.length ≤ d)
    (h : ∀ j ∈ T, ray v w a j = ray u w a j)
    {t : ℕ} (ht : 0 < t) (hd : w.length+t*a.length ≤ d) :
    ray v w a t = ray u w a t := by
  obtain ⟨c,hc⟩ := finite_modes hv w a s hs
  obtain ⟨e,he⟩ := finite_modes hu w a s hs
  have eq := disj_recover hcT h0 hts c e (fun j hj =>
    (hc j (hb j hj) (hlen j hj)).symm.trans
      ((h j hj).trans (he j (hb j hj) (hlen j hj))))
  rw [hc t ht hd,he t ht hd]
  exact Finset.sum_congr rfl fun y hy => by rw [eq y hy]

/-- Actual columns of the projection used by the log-rank proof. -/
theorem recover_F_sampled [Fintype Z] (z : X → Z → ℝ) (x : X)
    (v u : Key Z d → ℝ) (w a : List Z) (s : Finset ℝ) (h0 : 0 ∉ s)
    (hs : ∀ i, freq z x a i ≠ 0 → freq z x a i ∈ s)
    (T : Finset ℕ) (hcT : T.card = s.card)
    (hts : Alternates T ∨ ∀ x ∈ s, 0 < x) (hb : ∀ j ∈ T, 0 < j)
    (hlen : ∀ j ∈ T, w.length+j*a.length ≤ d)
    (h : ∀ j ∈ T, ray ((F z x).mulVec v) w a j =
        ray ((F z x).mulVec u) w a j)
    {t : ℕ} (ht : 0 < t) (hd : w.length+t*a.length ≤ d) :
    ray ((F z x).mulVec v) w a t = ray ((F z x).mulVec u) w a t :=
  recover_sampled (F_mem z x v) (F_mem z x u) w a s h0 hs T hcT hts hb hlen h ht hd

end Word

end OrderWindow
end
