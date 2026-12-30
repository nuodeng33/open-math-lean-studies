module

public import LogRank.PhotonLedger

/-! A column or a new linear operator may be selected after every answer. Tests on opposite branches may have unrelated success rates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

variable [Fintype I] [Fintype J]
variable {v : X → I → ℝ} {u : X → J → ℝ} {l w : ℝ}

theorem project_step (hz : ∀ i, z i ⬝ᵥ z i = 1)
    (hl : S ⊆ T) (hs : S.Nonempty) (hu : (T \ S).Nonempty)
    (hps : Pᵀ = P) (hpi : P * P = P) (hqs : Qᵀ = Q) (hqi : Q * Q = Q)
    (hdp : ∀ i ∈ T \ S, P *ᵥ z i = 0) (haq : ∀ i ∈ S, Q *ᵥ z i = 0)
    (hL : Earn z S l) (hR : Earn z (T \ S) w) :
    Earn z T (income (Share S T) (avg z S * P).trace (avg z (T \ S) * Q).trace +
      Share S T * l + (1-Share S T)*w) :=
  .step hs hu hl hL hR (independent hz hl hs hu hps hpi hqs hqi hdp haq)

theorem linear_step (hv : ∀ i, v i ⬝ᵥ v i = 1) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (ha : 1 ≤ a) (L : Matrix J I ℝ)
    (hc : ∀ t, (L *ᵥ t) ⬝ᵥ (L *ᵥ t) ≤ a * (t ⬝ᵥ t))
    (hl : S ⊆ T) (hs : S.Nonempty) (hd : (T \ S).Nonempty)
    (hpos : ∀ i ∈ S, L *ᵥ v i = u i) (hneg : ∀ i ∈ T \ S, L *ᵥ v i = -u i)
    (hL : Earn (signal v u) S l) (hR : Earn (signal v u) (T \ S) w) :
    Earn (signal v u) T
      (Share S T * (1-Share S T) / a * log a + Share S T * l + (1-Share S T)*w) :=
  .step hs hd hl hL hR (read_charge v u L ha hv hu hc hl hs hd hpos hneg)

theorem signal_budget (hv : ∀ i, v i ⬝ᵥ v i = 1) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (h : Earn (signal v u) T t) :
    t ≤ log ((Fintype.card J:ℝ)+Fintype.card I) := by
  simpa only [Fintype.card_sum,Nat.cast_add] using h.budget (signal_unit _ _ hv hu)

end LogRank.Photon
