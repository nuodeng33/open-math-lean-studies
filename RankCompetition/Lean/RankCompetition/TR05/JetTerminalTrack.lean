module

public import RankCompetition.TR05.JetTerminalTowers
public import RankCompetition.TR05.JetTerminalViews

/-!
Keep the first component as an auxiliary coefficient grid until its cancellation.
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
variable (z : Seed A B)

def carry (N : ℕ) : Aux A N →ₗ[ℝ] Grid A B where
  toFun x p := ∑ q : Fin N, x (p.1,q) * upto (dy z) q.val p.2
  map_add' := by intro x y; funext p; simp [add_mul,sum_add_distrib]
  map_smul' := by intro c x; funext p; simp [Finset.mul_sum,mul_assoc]

theorem carry_outer (x : A → ℝ) (q : Fin N) :
    carry z N (outer x (basisPoint q)) = outer x (upto (dy z) q.val) := by
  funext p
  simp [carry,outer,basisPoint,Pi.single_apply]

theorem carry_stamp (p : ℕ) (q : Fin N) : carry z N (stamp z p q) = mainCell z p q.val :=
  carry_outer z _ _

def permit (u N : ℕ) : Aux A N →ₗ[ℝ] Grid A B :=
  if u=0 then 0 else carry z N

variable (W : ℝ → Bands I A B) (s j : I) (U : Space A B)

def track (u N : ℕ) : Desk A B N :=
  (tow W s j ⊔ (quiet W s).prod U).comap
    (LinearMap.prodMap (permit z u N) LinearMap.id)

theorem track_add {v : Aux A N × Grid A B}
    (h : (permit z u N v.1,v.2) ∈ tow W s j) : v ∈ track z W s j U u N :=
  Submodule.mem_sup_left h

theorem track_ticket {x : Aux A N} (h : permit z u N x ∈ quiet W s) :
    (x,0) ∈ track z W s j U u N :=
  Submodule.mem_sup_right (show (permit z u N x,(0 : Grid A B)) ∈ (quiet W s).prod U from
    ⟨h,U.zero_mem⟩)

theorem track_back {y : Grid A B} (h : y ∈ U) :
    ((0 : Aux A N),y) ∈ track z W s j U u N :=
  Submodule.mem_sup_right (show (permit z u N 0,y) ∈ (quiet W s).prod U from
    ⟨by rw [map_zero]; exact (quiet W s).zero_mem,h⟩)

theorem track_front (h : front (track z W s j U u N) = ⊤) (x : Aux A N) :
    permit z u N x ∈ shown W s := by
  have hx : x ∈ front (track z W s j U u N) := by rw [h];trivial
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := hx
  change (permit z u N x,y) ∈ tow W s j ⊔ (quiet W s).prod U at hxy
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hxy
  change (permit z u N x,y).1 ∈ shown W s
  rw [← he,Prod.fst_add]
  exact (shown W s).add_mem (leading _ _ _ hp) (quiet_shown _ _ hq.1)

theorem track_last : back (track z W s j (shown W j) u N) ≤ shown W j := by
  intro y h
  change (permit z u N 0,y) ∈ tow W s j ⊔ (quiet W s).prod (shown W j) at h
  rw [map_zero] at h
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp h
  have e : p.1 + q.1 = 0 := congrArg Prod.fst he
  have h₁ : p.1 ∈ quiet W s := by
    rw [eq_neg_of_add_eq_zero_left e]
    exact (quiet W s).neg_mem hq.1
  change ((0 : Grid A B),y).2 ∈ shown W j
  rw [← he,Prod.snd_add]
  exact (shown W j).add_mem (trailing _ _ _ hp h₁) hq.2

end Terminal

end RankCompetition.TR05.Jet
