module

public import LogRank.NilWitness

/-! Even a projection that fixes the whole moment matrix can miss the square at every retained order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open MvPolynomial
variable [DecidableEq Z]
open Jet Matrix
variable [Fintype Z] {u v f : Key Z d → ℝ}

theorem square_blind {s t : ℕ} (ht : t ≤ s)
    (hf : reduce s (ordinary (concat f f)) = 0)
    (H : Square.Op Z d) (hc : ∀ i, Square.central (H.col i))
    (hb : ∀ i, Bounded 1 (H.col i)) :
    Square.read H (concat f f) t = 0 := by
  funext y
  have hv : Bounded s (Square.mixChain (fun i => H.col (y i))) :=
    fun a ha i => (bounded_mixChain _ (fun l => hb (y l)) a ha i).trans ht
  exact dot_zero (central_mixChain _ (fun i => hc (y i))) hv hf

theorem panel (hc : Square.central v) (hb : Bounded 1 v)
    (hf : reduce s (ordinary (concat f f)) = 0) :
    ∃ P : Square.Op Z d, Pᵀ=P ∧ P*P=P ∧ Moment.Contractive P ∧
      P * Square.hankel v = Square.hankel v ∧
      ∀ t ≤ s, ∀ H : Square.Op Z d, Square.read (P*H) (concat f f) t = 0 := by
  let M := Square.hankel v
  obtain ⟨U⟩ := Angle.frameOfSpace (LinearMap.range M.mulVecLin)
  have him (c : Key Z d → ℝ) : ∃ a, M *ᵥ a = U.op *ᵥ c := U.image.le ⟨c,rfl⟩
  refine ⟨U.op,U.trans,U.idem,proj_contractive U.trans U.idem,?_,?_⟩
  · apply mulVec_injective
    funext a
    rw [← mulVec_mulVec]
    exact U.fix ⟨a,rfl⟩
  intro t ht H
  refine square_blind ht hf _ (fun i => ?_) (fun i => ?_)
  · obtain ⟨a,ha⟩ := him (H.col i)
    change Square.central (U.op *ᵥ H.col i)
    rw [← ha]
    exact hc.hankel a
  obtain ⟨a,ha⟩ := him (H.col i)
  change Bounded 1 (U.op *ᵥ H.col i)
  rw [← ha]
  exact hb.hankel a

theorem blind_projection (j : ℕ) (hd : 2^j + 2^j ≤ d) :
    let I := Fin (2^j)
    ∃ (f v : Key I d → ℝ) (P : Square.Op I d),
      DegreeLE f (2^j) ∧ f (empty I d) = 0 ∧
      Compression.en f ≤ 1 ∧ Compression.en v ≤ 1 ∧
      v ∈ Submodule.span ℝ (Set.range (Jet.eval (Z := I) (d := d))) ∧
      0 < f ⬝ᵥ v ∧ Pᵀ=P ∧ P*P=P ∧ Moment.Contractive P ∧
      P * Square.hankel v = Square.hankel v ∧
      ∀ t ≤ j+1, ∀ H : Square.Op I d, Square.read (P*H) (concat f f) t = 0 := by
  let I := Fin (2^j)
  obtain ⟨f,v,hf,h0,hn,hv,hc,hb,hpos,hx⟩ :=
    witness (univ : Finset I) (by simp [I] : (univ : Finset I).card = 2^j) hd
  obtain ⟨P,hP⟩ := panel hc hb hx
  exact ⟨f,v,P,hf,h0,hn,hv,moment_span hc,hpos,hP⟩

end LogRank.NilTest
