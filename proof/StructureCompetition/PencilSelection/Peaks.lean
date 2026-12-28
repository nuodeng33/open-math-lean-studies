module

public import StructureCompetition.PencilSelection.PairHeads

/-!
# Strictly increasing maximum degrees before a high fifth gate

PAIR-OBSTRUCTION.md §1. Work with the original program, including
possible cancellations at each readout. A high fifth gate forces the
fourth maximum to be at least ten and all four rises to be strict.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem last_product {V : Reg} {n : ℕ} (h : Program initial (n+1) V) :
    ∃ U, Program initial n U ∧ ∃ p ∈ U, ∃ q ∈ U, V = augment U (p*q) := by
  cases h with
  | gate g hp hq => exact ⟨_,g,_,hp,_,hq,rfl⟩

theorem product_natDegree {p q : ℝ[X]} (h : 0 < (p*q).natDegree) :
    (p*q).natDegree = p.natDegree + q.natDegree := by
  have hn : p*q ≠ 0 := fun e => (show ¬0 < (p*q).natDegree by simp [e]) h
  exact natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)

theorem high_augment {V : Reg} {p f : ℝ[X]} {a : ℕ}
    (h : bounded V a) (hp : a < p.natDegree) (hf : f ∈ augment V p) :
    f ∈ V ∨ f.natDegree = p.natDegree := by
  obtain ⟨u,hu,b,rfl⟩ := mem_augment.mp hf
  by_cases hb : b = 0
  · exact Or.inl (by simpa only [hb,zero_smul,add_zero] using hu)
  have ht : u.natDegree < (b • p).natDegree := by
    rw [natDegree_smul _ hb]
    exact (h u hu).trans_lt hp
  exact Or.inr ((natDegree_add_eq_right_of_natDegree_lt ht).trans (natDegree_smul _ hb))

structure Peak (U V : Reg) (a : ℕ) where
  p : ℝ[X]
  q : ℝ[X]
  left : p ∈ U
  right : q ∈ U
  old : bounded U a
  rise : a < (p*q).natDegree
  last : V = augment U (p*q)

variable {U V : Reg} {a : ℕ}

def Peak.gen (S : Peak U V a) := S.p*S.q
def Peak.height (S : Peak U V a) := S.gen.natDegree

theorem Peak.sum (S : Peak U V a) : S.height = S.p.natDegree + S.q.natDegree :=
  product_natDegree ((Nat.zero_le _).trans_lt S.rise)

theorem Peak.bound (S : Peak U V a) : bounded V S.height := by
  intro f hf
  rw [S.last] at hf
  exact bounded_augment (bounded_mono S.old S.rise.le) le_rfl f hf

theorem Peak.max (S : Peak U V a) : S.height ≤ a+a :=
  S.sum.trans_le (Nat.add_le_add (S.old _ S.left) (S.old _ S.right))

theorem Peak.drop (S : Peak U V a) {f : ℝ[X]} (hf : f ∈ V) :
    f ∈ U ∨ f.natDegree = S.height :=
  high_augment S.old S.rise (S.last ▸ hf)

theorem Peak.degrees (S : Peak U V a) {f : ℝ[X]} (hf : f ∈ V) :
    f.natDegree ≤ a ∨ f.natDegree = S.height :=
  (S.drop hf).imp (S.old _) id

structure FastFour (V : Reg) where
  first : Reg
  second : Reg
  third : Reg
  start : Program initial 1 first
  L : Peak first second 2
  H : Peak second third L.height
  T : Peak third V H.height
  large : 10 ≤ T.height

theorem fast_four (h : Program initial 4 V) (hn : ¬ bounded V 9) : Nonempty (FastFour V) := by
  obtain ⟨W,hw,p,hp,q,hq,rfl⟩ := last_product h
  have hm : bounded W 8 := program_degree hw
  have ht : 10 ≤ (p*q).natDegree := by
    by_contra! he
    exact hn (bounded_augment (bounded_mono hm (by decide)) (by omega))
  obtain ⟨U,hu,r,hr,s,hs,rfl⟩ := last_product hw
  have hb : bounded U 4 := program_degree hu
  have hy : 4 < (r*s).natDegree := by
    by_contra! he
    have hg := bounded_augment hb he
    have := natDegree_mul_le (p := p) (q := q) |>.trans (Nat.add_le_add (hg _ hp) (hg _ hq))
    omega
  obtain ⟨A,ha,u,hu',v,hv',rfl⟩ := last_product hu
  have hd : bounded A 2 := program_degree ha
  have hx : 2 < (u*v).natDegree := by
    by_contra! he
    have hg := bounded_augment hd he
    have := natDegree_mul_le (p := r) (q := s) |>.trans (Nat.add_le_add (hg _ hr) (hg _ hs))
    omega
  let L : Peak A (augment A (u*v)) 2 := ⟨u,v,hu',hv',hd,hx,rfl⟩
  let H : Peak (augment A (u*v)) (augment (augment A (u*v)) (r*s)) L.height :=
    ⟨r,s,hr,hs,L.bound,lt_of_le_of_lt (L.max) hy,rfl⟩
  have hl : H.height < (p*q).natDegree := by
    have hy' := H.max
    have hx' := L.max
    omega
  exact ⟨⟨A,_,_,ha,L,H,⟨p,q,hp,hq,H.bound,hl,rfl⟩,ht⟩⟩

end
end StructureCompetition.PencilSelection
