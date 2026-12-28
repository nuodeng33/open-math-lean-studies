module

public import StructureCompetition.SignedGluing.Storage

/-!
# The signed transport bound for one actual pair

SIGNED-GLUING.md §2. Compare the fully restored product first with
the normalized approximation, then with the target. The only input to
the common prefix from this comparison is the sign.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def transportCost (K L : ℝ) := (K+L)*magnitude K

variable {A : Set TrialSpace} {P Q : Prefix} {σ : Bool} {K L d e : ℝ}
  {x y : TrialSpace}

theorem Nearby.mono (h : Nearby K d P Q) (hk : 0 ≤ K) (hd : d ≤ e) : Nearby K e P Q := by
  have he := mul_le_mul_of_nonneg_left hd hk
  exact ⟨h.u.trans he,h.v.trans he,h.h.trans he,h.residue.trans he⟩

theorem transport_cost_pos (hk : 1 ≤ K) (hl : 1 ≤ L) : 0 < transportCost K L :=
  mul_pos (by linarith only [hk,hl]) (zero_lt_one.trans_le (magnitude_one hk))

theorem Controlled.one_test (c : Controlled A K) (r : Restores A K L)
    (hx : x ∈ A) (hy : y ∈ A) (hp : TestPoint P x) (ha : y ∈ signedImage σ)
    (hd : dist x y < e) (hs : e < cutoff K) :
    |shift P σ e| ≤ (2*K+1)*e ∧ (chosen P σ e).h ≠ 0 ∧
    ∃ z, overPrefix (chosen P σ e) z ∧
      dist x z ≤ transportCost K L * rate (residue P) e := by
  have hk := zero_le_one.trans c.one
  have he := dist_nonneg.trans_lt hd
  have he' := hs.le.trans (cutoff_le c.one)
  obtain ⟨ho,v,q,hv,hq⟩ := active_exists (c.regular y hy) ha
  obtain ⟨hb,hn⟩ := c.active y hy v hv
  have hm := (c.diff x hx y hy).mono hk hd.le
  have hη := c.eta x hx
  have hi := c.inv x hx
  rw [hp.recover] at hm hη hi
  have hQ := square_norm _ hn
  rw [hq] at hQ
  obtain ⟨hw,w,ht⟩ := common_transport c.one hη he he' hm ho (c.regular y hy).base_h
    (c.inv y hy) hQ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tolerance_changes c.one hη he he' hw
  refine ⟨hw,chosen_regular c.one hi hp.1 hs hw,_,hp.shifted σ e v w,?_⟩
  have ht' := rows_dist ht
  rw [← hq,dist_comm] at ht'
  have hr := r.bound hy hx hb hn ((dist_comm y x).trans_le (hd.le.trans h₁))
    h₂ (ht'.trans h₃) h₄
  rw [hv.restored] at hr
  have hp' := c.pair x hx y hy
  rw [hp.fixed] at hp'
  apply (dist_triangle x (normalized y) _).trans
  rw [transportCost,mul_assoc,add_mul]
  exact add_le_add (hp'.trans (mul_le_mul_of_nonneg_left (hd.le.trans h₁) hk)) hr

end
end StructureCompetition.SignedGluing
