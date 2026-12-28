import Chapter10SelectLift

/-! Forcing the shared coordinates and both layers at every root of a candidate. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four
open Radial (arm degreeAt Incidence)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 2500000


def tested : List ℕ := [0,1,2,3,4,12,13,14,15,24,25,26,27,36,38]

def Matches (u : Config) (y v : ℝ) (d : Thirteen) : Prop :=
  ∀ i ∈ tested, arm (frame u) d v i = fittedRow u y i v

theorem k_ne (u : Config) : u.k ≠ 0 := by
  have ha : 0 < u.p.a := u.good.1
  intro h
  have he := u.cube
  rw [h,zero_pow (by decide : 3 ≠ 0)] at he
  exact ha.ne he

variable (u : Config) {y : ℝ} {a : Marks45.Chart}

theorem recovered_frame (h : Incidence a (u.p.target y)) : a.1 = frame u := by
  have m := h.central_parameters
  have k : a.1 0 = u.k := (Odd.strictMono_pow (by decide : Odd 3)).injective
    (m.α.trans u.cube.symm)
  have n : a.1 3 = u.n := by
    apply mul_left_cancel₀ (k_ne u)
    exact (congrArg (fun t => t*a.1 3) k.symm).trans (m.t.trans u.prod.symm)
  funext i
  fin_cases i
  · exact k
  · exact h.first.lead.trans (congrArg (fun t => -t/3) k)
  · exact h.first.res.trans (congrArg (fun t => (-671/516)*t) k)
  · exact n
  · exact h.second.lead.trans (congrArg (fun t => -t/3) n)
  · change a.1 5 = _
    rw [h.second.res,k,n]
    rfl
  · change a.1 6 = 1+7*(u.k*u.n)/3
    rw [h.scale (Selection.target_top _ _),k,n]
    ring
  · exact m.e
  · exact h.pure.a
  · exact h.pure.r
  · exact h.pure.s

theorem recovered_layers (h : Incidence a (u.p.target y)) (i : ℕ) (hi : i ∈ tested) :
    Radial.hi a i = sextic u y i ∧ Radial.lo a i = quintic u y i := by
  have k : a.1 0 = u.k := congrFun (recovered_frame u h) 0
  have n : a.1 3 = u.n := congrFun (recovered_frame u h) 3
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨h.pure.f0,h.pure.g0⟩
  · exact ⟨h.pure.f1,h.pure.g1⟩
  · exact ⟨h.pure.f2,h.pure.g2⟩
  · exact ⟨h.pure.f3,h.pure.g3⟩
  · exact ⟨h.pure.f4,h.pure.g4⟩
  · rw [h.first.f12,h.first.g12,k]
    exact ⟨rfl,rfl⟩
  · rw [h.first.f13,h.first.g13,k]
    exact ⟨rfl,rfl⟩
  · rw [h.first.f14,h.first.g14,k]
    exact ⟨rfl,rfl⟩
  · rw [h.first.f15,h.first.g15,k]
    exact ⟨rfl,rfl⟩
  · rw [h.second.f24,h.second.g24,k,n]
    exact ⟨rfl,rfl⟩
  · rw [h.second.f25,h.second.g25,k,n]
    exact ⟨rfl,rfl⟩
  · rw [h.second.f26,h.second.g26,k,n]
    exact ⟨rfl,rfl⟩
  · rw [h.second.f27,h.second.g27,k,n]
    exact ⟨rfl,rfl⟩
  · exact ⟨h.central_parameters.f36.trans (add_comm u.p.s u.p.h),h.central_parameters.g36⟩
  · exact ⟨h.central_parameters.f38.trans (add_comm (slope u y 1) (intercept u y 1)),h.central_parameters.g38⟩

theorem recovered_mark {v : ℝ} (h : Incidence a (u.p.target y)) (hv : root a v) :
    Matches u y v (interpolate a v) := by
  intro i hi
  have e := Radial.arm_row hv i
  have f : a.1 = frame u := recovered_frame u h
  obtain ⟨A,B⟩ := recovered_layers u h i hi
  have c : (frame u) 8 = -1 := rfl
  rw [f,A,B,c,neg_one_mul,← sub_eq_add_neg] at e
  exact e

#print axioms recovered_frame
#print axioms recovered_mark
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
