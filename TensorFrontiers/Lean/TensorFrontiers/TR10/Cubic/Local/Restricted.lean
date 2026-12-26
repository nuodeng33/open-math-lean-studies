module

public import TensorFrontiers.TR10.Cubic.Local.Quiet

/-! Products on each distinguished star have strictly smaller order than both terms under comparison. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

open scoped Matrix
variable [DecidableEq ι] [DecidableEq κ]
  {i : ι} {A : κ → ℂ} {s : Run σ T p c} {C : Chart p c i A}
variable {j k : ι} {B D : κ → ℂ} {J : Chart p c j B} {K' : Chart p c k D}
  {X : Center s C} {Y : Center s J} {Z : Center s K'}

structure Far (C : Chart p c i A) (J : Chart p c j B) : Prop where
  disj : Disjoint C.S J.S
  vanish : ∀ t ∈ C.S, B t = 0
  gap : ∀ t ∈ J.S, ∀ l ∈ C.B, p t l = 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem scale_div {r b : R} {x y z : κ → R}
    (S : Finset κ) (ha : s.ε ∣ form s.w x y z)
    (hr : r ∣ s.ε) (ho : ∀ t ∉ S, r ∣ b * (s.w t * x t * y t * z t)) :
    r ∣ b * starForm S (s.w * x) y z := by
  have h : form s.w x y z = starForm S (s.w * x) y z +
      ∑ t ∈ Sᶜ, s.w t * x t * y t * z t := by
    rw [form,← Finset.sum_add_sum_compl S];rfl
  have hw := dvd_mul_of_dvd_right (hr.trans ha) b
  rw [h,mul_add] at hw
  have hh := Finset.dvd_sum (s := Sᶜ) (fun t ht => ho t (Finset.mem_compl.mp ht))
  rw [← Finset.mul_sum] at hh
  exact (dvd_add_left hh).mp hw

variable {θ : R}

theorem pair_near (M : Neighbors s C)
    (hJ : Far C J) (a : Active X) (b : Active Y)
    (m : R) (he : θ ∣ s.ε) (hs : θ ∣ a.d * b.d * m) {l : ι} (hl : l ∈ C.B) :
    θ ∣ (b.d * m) * starForm C.S (s.w * X.f) (fun t => M.P t l) b.u := by
  have hv := M.row _ hl
  have hpair : θ ∣ m * starForm C.S (s.w * X.f) (fun t => M.P t l) Y.f := by
    refine scale_div C.S (X.row.dvd hv Y.row) he ?_
    intro t ht
    by_cases hj : t ∈ J.S
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (he.trans (M.bound l hl t (hJ.gap _ hj _ hl))) _) _) _
    rw [a.outside t ht,b.outside t hj]
    convert dvd_mul_of_dvd_left hs (s.w t * a.u t * M.P t l * b.u t) using 1
    ring
  have hh : starForm C.S (s.w * X.f) (fun t => M.P t l) Y.f =
      starForm C.S (s.w * X.f) (fun t => M.P t l) (b.d • b.u) :=
    Finset.sum_congr rfl fun t ht => by rw [b.outside t (Finset.disjoint_left.mp hJ.disj ht)];rfl
  rwa [hh,star_smul,← mul_assoc,mul_comm m] at hpair

theorem star_negligible [IsDomain R] (M : Neighbors s C)
    (hJ : Far C J) (hK : Far C K')
    (a : Active X) (b : Active Y) (d : Active Z) (he : θ ∣ s.ε)
    (hs : θ ∣ a.d * b.d * d.d) :
    Tiny σ θ (starForm C.S (s.w * X.f) Y.f Z.f) := by
  have hj (t) (ht : t ∈ C.S) := Finset.disjoint_left.mp hJ.disj ht
  have hk (t) (ht : t ∈ C.S) := Finset.disjoint_left.mp hK.disj ht
  have hh : starForm C.S (s.w * X.f) Y.f Z.f =
      (b.d * d.d) * starForm C.S (s.w * X.f) b.u d.u := by
    rw [starForm,starForm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [b.outside t (hj t ht),d.outside t (hk t ht)]
    ring
  rw [hh]
  refine star_tiny (X.saturates M.P M.row) b.u d.u
    (fun t ht => (b.residue t (hj t ht)).trans (hJ.vanish _ ht))
    (fun t ht => (d.residue t (hk t ht)).trans (hK.vanish _ ht)) _ _ ?_ ?_ ?_
  · intro l hl m hm
    have hx := X.divide a.divides a.factors (M.row _ hl) (M.row _ hm)
    obtain ⟨u,hu⟩ := hx
    rw [hu]
    convert dvd_mul_of_dvd_left hs u using 1
    ring
  · exact fun _ hl => pair_near M hJ a b _ he hs hl
  intro l hl
  rw [mul_comm b.d d.d]
  exact pair_near M hK a d _ he (by rwa [mul_right_comm] at hs) hl

end TensorFrontiers.TR10.Cubic.Local
