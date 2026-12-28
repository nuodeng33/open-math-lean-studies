import RealBlind
import RealGram

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d n : ℕ} {a b C : ℝ}

open LogRank.NilTest LogRank.Square LogRank.Grade

open OrderWindow

/-- A single sampling schedule per scalar budget, independent of the points. -/
def BlindPlan (D : ℕ → Finset ℕ) : Prop :=
  ∀ s, 2*s ≤ (D s).card ∧ (∀ k ∈ D s, 0 < k) ∧ Alternates (D s)

def probes (z : X → Z → ℝ) (c : X → ℝ) (T : Finset ℕ) (i : T) :=
  moment z c 0 (i.val-1)

/-- No site list or matrix data are received by the decoder. -/
def blindDecode (s : ℕ) (T : Finset ℕ) (v : T → ℝ) (R : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (R^(j+1))^2 * predict s T v (j+1)

def blindPrice (D : ℕ → Finset ℕ) (s : ℕ) (z : X → Z → ℝ) (c : X → ℝ) (R : ℝ) (n : ℕ) :=
  blindDecode s (D s) (probes z c (D s)) R n

theorem blind_exact {s : ℕ} {T : Finset ℕ}
    (z : X → Z → ℝ) (c : X → ℝ) (hs : (entries z).card ≤ s)
    (hc : 2*s ≤ T.card) (hp : ∀ k ∈ T, 0 < k) (ht : Alternates T)
    (n : ℕ) : predict s T (probes z c T) (n+1) = moment z c 0 n := by
  obtain ⟨w,hw⟩ := sum_modes z c 0 (mem_entries z)
  let v : Signal s := ⟨entries z,notMem_erase _ _,hs,w⟩
  have hv (j : ℕ) : v.value (j+1) = moment z c 0 j := (hw j).symm
  have he (k : T) : v.value k.val = probes z c T k := by
    unfold probes
    rw [← hv,Nat.sub_add_cancel (hp _ k.property)]
  exact (predict_exact v ht hc _ he _).trans (hv n)

theorem blind_price_eq {D : ℕ → Finset ℕ} (hD : BlindPlan D)
    (z : X → Z → ℝ) (c : X → ℝ) (R : ℝ) (n : ℕ) {s : ℕ} (hs : (entries z).card ≤ s) :
    blindPrice D s z c R n = score z c R n := by
  obtain ⟨hc,hp,ht⟩ := hD s
  unfold blindPrice blindDecode
  exact sum_congr rfl fun j _ => congrArg ((R^(j+1))^2 * ·) (blind_exact z c hs hc hp ht j)

def BlindPasses (D : ℕ → Finset ℕ) (T : Finset ℕ) (k d : ℕ) (C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (x : X) (f : X → Unit → Bool)
    (p : Key Z d → ℝ) (a L R ε : ℝ),
    0 < a → a ≤ ε → ε ≤ 1 → 2*(k:ℝ) ≤ L → (2*(k:ℝ)/L)^k ≤ ε → 1 ≤ R →
    ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2 →
    DegreeLE p k → p (empty Z d) = 0 → en p ≤ 1 →
    let u := damp Z d L *ᵥ p
    let q := quad (-a) u
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ u =
      (a/2) * (Paths.signed f i () - Paths.signed f x ())) →
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ q = 0) →
    (∀ t ∈ T, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ pos (fun _ => 1) d z x) →
      en (Square.read H q t) ≤ ε^2*(1+Angle.mass H)) →
    ∀ s, (entries (fun i => z i - z x)).card ≤ s → ∀ c : X → ℝ,
      (∑ i, c i * ((a/2) * (Paths.signed f i () - Paths.signed f x ())))^4 ≤
        (C*ε) * (blindPrice D s (fun i => z i - z x) c R (d+d))^2

theorem covers_blind {D : ℕ → Finset ℕ} (hD : BlindPlan D) {T : Finset ℕ} (hC : 0 ≤ C) :
    BlindPasses D T k d C ↔ CoversFits T k d C := by
  rw [← equivalent hC]
  unfold Passes BlindPasses
  constructor
  · intro h X Z hX hZ z x f p a L R ε ha hε h1 hk hL hR hdim hdeg hp hen u q hf hq hT c
    let b := (entries (fun i => z i - z x)).card
    have hh := h z x f p a L R ε ha hε h1 hk hL hR hdim hdeg hp hen hf hq hT b le_rfl c
    rw [blind_price_eq hD _ _ _ _ le_rfl] at hh
    exact hh
  intro h X Z hX hZ z x f p a L R ε ha hε h1 hk hL hR hdim hdeg hp hen u q hf hq hT s hs c
  rw [blind_price_eq hD _ _ _ _ hs]
  exact h z x f p a L R ε ha hε h1 hk hL hR hdim hdeg hp hen hf hq hT c

end BoundaryGram
end
