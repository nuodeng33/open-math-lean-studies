import ShoalGlue
import Mathlib.Tactic.Choose

namespace LocalArity
open Finset
noncomputable section
variable {R ι : Type*} [CommRing R] {M J : Ideal R}

def leads (M J : Ideal R) (a b : R) : Prop :=
  ∃ s ∉ M, ∃ t : R, s * b - t * a ∈ J

def branch (M J : Ideal R) : Prop := ∀ a b : R, leads M J a b ∨ leads M J b a

theorem leads_self (hM : M.IsMaximal) (J : Ideal R) (a : R) : leads M J a a :=
  ⟨1,hM.isPrime.one_notMem,1,by rw [sub_self]; exact J.zero_mem⟩

theorem leads_trans (hM : M.IsMaximal) {a b c : R}
    (h : leads M J a b) (h' : leads M J b c) : leads M J a c := by
  obtain ⟨s,hs,t,ht⟩ := h
  obtain ⟨u,hu,v,hv⟩ := h'
  refine ⟨s*u,hM.isPrime.mul_notMem hs hu,v*t,?_⟩
  have h0 := J.add_mem (J.mul_mem_left s hv) (J.mul_mem_left v ht)
  rw [show s*(u*c-v*b)+v*(s*b-t*a) = s*u*c-v*t*a by ring] at h0
  exact h0

theorem pivot (hM : M.IsMaximal) (h : branch M J) (z : ι → R)
    (S : Finset ι) (hs : S.Nonempty) : ∃ i ∈ S, ∀ j ∈ S, leads M J (z i) (z j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert x S _ ih =>
    by_cases hp : S.Nonempty
    · obtain ⟨i,hi,he⟩ := ih hp
      rcases h (z x) (z i) with hx|hx
      · refine ⟨x,mem_insert_self _ _,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact leads_self hM _ _
        · exact leads_trans hM hx (he j hj)
      · refine ⟨i,mem_insert_of_mem hi,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact hx
        · exact he j hj
    · rw [not_nonempty_iff_eq_empty.mp hp]
      exact ⟨x,mem_insert_self _ _,fun j hj => by
        rw [mem_singleton.mp hj]
        exact leads_self hM _ _⟩

theorem eliminate (hM : M.IsMaximal) (h : branch M J) (z : ι → R)
    (S : Finset ι) (hs : S.Nonempty) :
    ∃ i ∈ S, ∃ a b : ι → R, (∀ j, a j ∉ M) ∧
      ∀ j ∈ S, a j * z j - b j * z i ∈ J := by
  classical
  obtain ⟨i,hi,he⟩ := pivot hM h z S hs
  have h0 : ∀ j, ∃ s ∉ M, ∃ t : R, j ∈ S → s * z j - t * z i ∈ J := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨s,hs',t,ht⟩ := he j hj
      exact ⟨s,hs',t,fun _ => ht⟩
    · exact ⟨1,hM.isPrime.one_notMem,0,fun e => (hj e).elim⟩
  choose a ha hb using h0
  choose b hc using hb
  exact ⟨i,hi,a,b,ha,hc⟩

end
end LocalArity
