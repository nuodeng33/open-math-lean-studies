module

public import RankCompetition.TR05.JetTerminalReceive
public import RankCompetition.TR05.JetTerminalTrack

/-!
Simultaneous transmission to a first and a last receiver.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
variable {W : ℝ → Bands I A B} {i s j o : I} {z y w : Seed A B}
    {n l v : ℕ}

theorem Carries.crossX (h : Carries W i s j N z) {p : ℕ} (hp : p<N) (t : B → ℝ) :
    outer (dx z p) t ∈ quiet W i := ⟨_,_,h.right t hp⟩

theorem Carries.crossY (h : Carries W i s j N z) {p : ℕ} (hp : p<N) (t : A → ℝ) :
    outer t (dy z p) ∈ quiet W i := ⟨_,_,h.left t hp⟩

theorem Carries.totals (h : Carries W i s j N z) {p : ℕ} (hp : p<N) (t : B → ℝ) :
    outer (upto (dx z) p) t ∈ quiet W i := by
  have he : outer (upto (dx z) p) t = ∑ q ∈ range (p+1), outer (dx z q) t := by
    funext l
    simp [upto,before,outer,Finset.sum_apply,sum_mul]
  rw [he]
  exact (quiet W i).sum_mem (fun q hq => h.crossX (by have := mem_range.mp hq;omega) t)

theorem Carries.along (h : Carries W i s j N z)
    (p : ℕ) (q t : Fin N) (hp : p<N) (he : p+q.val=N-1+t.val) :
    joint z p q.val - joint z (N-1) t.val ∈ tow W s j := by
  have hv := h.pairs.walk p t.val (N-1-p) (by omega) (by omega)
  rw [show p+(N-1-p)=N-1 by omega,show t.val+(N-1-p)=q.val by omega] at hv
  simpa only [neg_sub] using (tow W s j).neg_mem hv

theorem routed (h : Carries W i s j N z) (g : Carries W s j o n y)
    (f : Carries W j i s l w) (u v : ℕ) (U : Space A B) (hle : shown W j ≤ U)
    (hm : 0<v → ∀ p<n, ∀ x, outer x (upto (dy y) p) ∈ U) :
    trial N n l u v z y w ≤ track z W s j U u N := by
  intro x hx
  apply hx
  constructor
  · exact fun _ hp t => track_back _ _ _ _ _ (hle (quiet_shown _ _ (f.crossX hp t)))
  · exact fun _ hp t => track_back _ _ _ _ _ (hle (quiet_shown _ _ (f.crossY hp t)))
  · exact fun p q e => track_back _ _ _ _ _ (hle (leading _ _ _ (g.pairs.cell p q e)))
  · exact fun p q hp hq =>
      track_back _ _ _ _ _ (hle (leading _ _ _ (g.pairs.walk p q 1 hp hq)))
  · exact fun hv p hp t => track_back _ _ _ _ _ (hm hv p hp t)
  · exact fun p hp => track_back _ _ _ _ _ (hle (constant_in W (fun t _ => (h t).dir j p hp)))
  · intro hu x
    apply track_ticket
    simp [permit,hu]
  · intro p hp q
    apply track_ticket
    by_cases hu : u=0
    · simp [permit,hu]
    rw [permit,ite_eq_right hu,stamp,carry_outer]
    exact g.totals hp _
  · intro hu p q hp
    apply track_add
    rw [permit,ite_eq_right hu.ne',pair,carry_stamp]
    exact h.pairs.cell p q.val hp
  intro hu p q t hp he
  apply track_add
  rw [permit,ite_eq_right hu.ne',Prod.fst_sub,Prod.snd_sub,map_sub]
  simp only [pair,carry_stamp]
  exact h.along p q t hp he

theorem firstPass (h : Carries W i s j N z) (g : Carries W s j o n y)
    (f : Carries W j i s l w) (h₀ : front (trial N n l u v z y w) = ⊤) (hu : 0<u)
    (p : ℕ) (hp : p<N) (x : A → ℝ) : outer x (upto (dy z) p) ∈ shown W s := by
  have e := routed h g f u v ⊤ le_top (fun _ _ _ _ => trivial)
  have h₁ : front (track z W s j ⊤ u N) = ⊤ := top_unique (h₀ ▸
    (show front (trial N n l u v z y w) ≤ front (track z W s j ⊤ u N) from
      Submodule.map_mono e))
  have ht := track_front z W s j ⊤ h₁ (outer x (basisPoint (⟨p,hp⟩ : Fin N)))
  rw [permit,ite_eq_right hu.ne',carry_outer] at ht
  exact ht

theorem lastPass (h : Carries W i s j N z) (g : Carries W s j o n y)
    (f : Carries W j i s l w) (u v : ℕ)
    (hm : 0<v → ∀ p<n, ∀ x, outer x (upto (dy y) p) ∈ shown W j) :
    back (trial N n l u v z y w) ≤ shown W j :=
  le_trans (Submodule.comap_mono (routed h g f u v _ le_rfl hm)) (track_last z W s j)

end Terminal

end RankCompetition.TR05.Jet
