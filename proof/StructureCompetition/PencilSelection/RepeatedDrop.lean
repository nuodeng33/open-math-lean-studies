module

public import StructureCompetition.PencilSelection.SquareExpansion

/-!
# Two discrete restrictions on a repeated high product

SEVEN-FLAG.md §1. If a doubled peak is already present, the
next square with the same leading degrees can reach at most a
plus its predecessor. Above both lower contributions the offset
degree must itself be an old pivot.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def DropTest (D : Finset ℕ) (a b z : ℕ) : Prop :=
  z ∉ D ∧ z ≤ a+b ∧ (z = a+b ∨ a+b ∈ D) ∧
    (a=b → Tall D a → z ≤ a+previous D a ∧
      (max a (2*previous D a) < z → z-a ∈ D))

instance (D : Finset ℕ) (a : ℕ) : Decidable (Tall D a) := by
  unfold Tall
  infer_instance

instance (D : Finset ℕ) (a b z : ℕ) : Decidable (DropTest D a b z) := by
  unfold DropTest
  infer_instance

variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]}
  {a n : ℕ} {p q : ℝ[X]}

theorem GateRows.drop_square (h : GateRows V D e) (hv : Program initial n V)
    (ht : Tall D a) (ha : 0 < a) (hp : SameRow V a p) (hq : SameRow V a q) :
    let z := (rowRemainder D e (p*q)).natDegree
    z ≤ a+previous D a ∧ (max a (2*previous D a) < z → z-a ∈ D) := by
  obtain ⟨u,v,w,hu,hw,hm,hd,he⟩ := h.repeated hv ht ha hp hq p
  let t := (p-u)+(q-v)
  let L := 0-(u-p)*(v-p)+w
  have ht' : t ∈ V := V.add_mem (V.sub_mem hp.mem hu.mem) (V.sub_mem hq.mem hw.mem)
  have hr : t.natDegree ≤ previous D a := (natDegree_add_le ..).trans
    (max_le (hp.difference hu h) (hq.difference hw h))
  have hl : L.natDegree ≤ max a (2*previous D a) := by
    have h₁ : ((u-p)*(v-p)).natDegree ≤ 2*previous D a := by
      rw [two_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add (hu.difference hp h) (hw.difference hp h))
    rw [show L = -((u-p)*(v-p))+w by unfold L;ring]
    apply (natDegree_add_le ..).trans
    rw [natDegree_neg]
    exact max_le (h₁.trans (le_max_right ..)) (hd.trans (le_max_left ..))
  have eq : rowRemainder D e (p*q) = p*t+L := by
    rw [he,sub_self,zero_mul,add_assoc]
  dsimp only
  rw [eq]
  constructor
  · have hlt := previous_lt D ha
    exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans
      (Nat.add_le_add hp.degree.le hr)) (hl.trans (by omega)))
  intro hbig
  have hgt : L.natDegree < (p*t).natDegree := by
    have := natDegree_add_le (p := p*t) (q := L)
    omega
  have hn : t ≠ 0 := by intro hz; rw [hz,mul_zero,natDegree_zero] at hgt;omega
  rw [natDegree_add_eq_left_of_natDegree_lt hgt,natDegree_mul hp.normal.ne_zero hn,
    hp.degree,Nat.add_sub_cancel_left]
  exact h.shape _ ht' hn

theorem GateRows.drop_test (h : GateRows V D e) (hv : Program initial n V)
    (hp : GateInput V p) (hq : GateInput V q) (hn : p*q ∉ V) :
    DropTest D p.natDegree q.natDegree (rowRemainder D e (p*q)).natDegree := by
  have hd := hp.monic.natDegree_mul hq.monic
  have he := (h.rem_degree (p*q)).trans_eq hd
  refine ⟨(h.enter hn).2,he,?_,?_⟩
  · rcases he.eq_or_lt with hm|hm
    · exact Or.inl hm
    have hx : (rowProjection D e (p*q)).natDegree = p.natDegree+q.natDegree := by
      have hr := natDegree_add_eq_left_of_natDegree_lt (p := p*q)
        (q := -(rowRemainder D e (p*q))) (by rw [natDegree_neg,hd]; exact hm)
      rw [rowRemainder,neg_sub,add_sub_cancel] at hr
      exact hr.trans hd
    have hz : rowProjection D e (p*q) ≠ 0 := by
      intro hz
      rw [hz,natDegree_zero] at hx
      omega
    exact Or.inr (hx ▸ h.shape _ (h.proj_mem _) hz)
  intro heq ht
  exact h.drop_square hv ht hp.positive ⟨hp.mem,hp.monic,rfl⟩ ⟨hq.mem,hq.monic,heq.symm⟩

end
end StructureCompetition.PencilSelection
