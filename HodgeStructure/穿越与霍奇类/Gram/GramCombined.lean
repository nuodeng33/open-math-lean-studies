import GramInterior

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d n : ℕ} {a b C : ℝ}

open LogRank.NilTest LogRank.Square LogRank.Grade

def entries (z : X → Z → ℝ) : Finset ℝ :=
  (univ.image (fun p : X × X => z p.1 ⬝ᵥ z p.2)).erase 0

theorem mem_entries (z : X → Z → ℝ) : supported z 0 (entries z) := by
  intro i l h
  refine Finset.mem_erase.mpr ⟨h,?_⟩
  exact Finset.mem_image.mpr ⟨(i,l),mem_univ _,by rw [zero_add]⟩

/-- The input to this linear system consists of the distinct nonzero
values and one finite window of scalar readings. -/
def Matches (S : Finset ℝ) (j : ℕ) (y : Fin S.card → ℝ) (w : ℝ → ℝ) :=
  ∀ i : Fin S.card, (∑ u ∈ S, w u * u^(j+i.val+1)) = y i

def fitWindow (S : Finset ℝ) (j : ℕ) (y : Fin S.card → ℝ) :=
  if h : ∃ w, Matches S j y w then h.choose else (0 : ℝ → ℝ)

def fromWindow (z : X → Z → ℝ) (c : X → ℝ) (j : ℕ) (r : ℝ) (n : ℕ) :=
  let S := entries z
  let p := fitWindow S j (fun i => moment z c 0 (j+i.val))
  ∑ t ∈ range n, (r^(t+1))^2 * ∑ u ∈ S, p u * u^(t+1)

theorem window_exact (z : X → Z → ℝ) (c : X → ℝ) (j : ℕ) (r : ℝ) (n : ℕ) :
    fromWindow z c j r n = score z c r n := by
  let S := entries z
  let y := fun i : Fin S.card => moment z c 0 (j+i.val)
  obtain ⟨w,hw⟩ := sum_modes z c 0 (mem_entries z)
  have hm : Matches S j y w := fun i => (hw (j+i.val)).symm
  have he : ∃ u, Matches S j y u := ⟨w,hm⟩
  have hp : Matches S j y (fitWindow S j y) := by
    rw [fitWindow,dite_eq_left he]
    exact he.choose_spec
  have eq := OrderWindow.recover S (notMem_erase _ _) (fitWindow S j y) w (j+1)
    (fun t ht => by
      rw [show j+1+t = j+t+1 by omega]
      exact (hp ⟨t,ht⟩).trans (hm ⟨t,ht⟩).symm)
  change (∑ t ∈ range n, (r^(t+1))^2 * ∑ u ∈ S, fitWindow S j y u * u^(t+1)) =
    ∑ t ∈ range n, (r^(t+1))^2 * moment z c 0 t
  apply sum_congr rfl
  intro t _
  rw [hw]
  exact congrArg ((r^(t+1))^2 * ·) (sum_congr rfl fun u hu => by rw [eq u hu])

/-- Same antecedent as LiftOrders.lean at 0c7a1e67. Only the final
price is expressed through the shared finite-frequency theorem. -/
def WindowPasses (startAt : ℕ) (T : Finset ℕ) (k d : ℕ) (C : ℝ) : Prop :=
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
    ∀ c : X → ℝ,
      (∑ i, c i * ((a/2) * (Paths.signed f i () - Paths.signed f x ())))^4 ≤
        (C*ε) * (fromWindow (fun i => z i - z x) c startAt R (d+d))^2

theorem covers_window (j : ℕ) {T : Finset ℕ} (hC : 0 ≤ C) :
    WindowPasses j T k d C ↔ CoversFits T k d C := by
  rw [← equivalent hC]
  unfold Passes WindowPasses
  simp only [window_exact]

theorem necessary (j : ℕ) {T : Finset ℕ} (hC : 0 ≤ C) (h : WindowPasses j T k d C)
    (hd : 2*k ≤ d) (hs : 1 ≤ n) (hk : 6*n ≤ k) : Hits T n :=
  CoversFits.band ((covers_window j hC).mp h) hd hs hk

theorem empty_window (j : ℕ) (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    (∃ c : ℝ, 0 ≤ c ∧ WindowPasses j ∅ k d c) ↔ k ≤ 5 := by
  rw [← empty_threshold hk hd]
  apply exists_congr
  intro c
  exact and_congr_right fun hc => (covers_window j hc).trans (equivalent hc).symm

end BoundaryGram
end
