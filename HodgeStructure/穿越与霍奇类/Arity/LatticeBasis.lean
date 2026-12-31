import LocalToGlobal

namespace BitWindows.Bits
variable {W X J : Type*} [AddCommGroup W] {B : Bits W X} {k : ℕ}
    {b : J → W}

def identical (X : Type*) (f : X → ℤ) : X → ℤ := f

theorem idCommon (B : Bits W X) (k : ℕ) : B.Common (identical X) k :=
  fun _ _ => ⟨AddMonoidHom.id _, fun _ _ _ => rfl⟩

noncomputable def weighted (B : Bits W X) (k : ℕ) (b : J → W)
    (s : Finset J) (x : X) : ℤ :=
  2^(s.card-k) * B.mon (s.toList.map b) x

theorem weightFrame (hk : 1 ≤ k) (B : Bits W X) (b : J → W) (s : Finset J) :
    (B.frame k (pair (identical X)) b s).1 = B.weighted k b s := by
  funext x
  rw [frame,weight hk,List.length_map,Finset.length_toList,weighted]

theorem generated (hk : 1 ≤ k) (B : Bits W X) (l : List W) :
    (B.extend k (pair (identical X)) l).1 ∈ B.lattice k := by
  by_cases hl : l.length ≤ k
  · rw [B.short k _ hl]
    exact AddSubgroup.subset_closure (k := {g | B.Test k g}) (a := B.mon l)
      ⟨l,hl,B.subsetMon (l := l) (fun _ hx => hx)⟩
  match l with
  | [] => simp at hl
  | [_] => simp at hl; omega
  | a::b::t =>
    rw [B.long k _ a b (by simp only [List.length_cons] at hl; omega),
      Prod.fst_sub,Prod.fst_add]
    exact (B.lattice k).sub_mem ((B.lattice k).add_mem
      (generated hk B (a::t)) (generated hk B (b::t))) (generated hk B ((a+b)::t))
termination_by l.length
decreasing_by all_goals simp

variable [Fintype J] [DecidableEq J]

theorem uniqueWeights (hk : 1 ≤ k) (hr : B.realizes b) (u z : Finset J → ℤ)
    (he : ∑ s, u s • B.weighted k b s = ∑ s, z s • B.weighted k b s) : u = z := by
  have h : (∑ s, (u s-z s) • B.frame k (pair (identical X)) b s).1 = 0 := by
    simp only [Prod.fst_sum,Prod.smul_fst,weightFrame hk,sub_smul,
      Finset.sum_sub_distrib,Prod.fst_sub,he,sub_self]
  funext s
  exact sub_eq_zero.mp (independent hk hr (identical X) (fun s => u s - z s) h s)

theorem exactBasis (hk : 1 ≤ k)
    (gen : ∀ a : W, ∃ l : List J, a = (l.map b).sum) (hr : B.realizes b)
    (f : X → ℤ) : f ∈ B.lattice k ↔
      ∃! z : Finset J → ℤ, (∑ s, z s • B.weighted k b s) = f := by
  constructor
  · intro hf
    obtain ⟨y,z,hz⟩ := hasValue hk (idCommon B k) gen hr ⟨f,hf⟩
    have p := congrArg Prod.fst hz
    simp only [Prod.fst_sum,Prod.smul_fst,weightFrame hk] at p
    exact ⟨z,p,fun u hu => uniqueWeights hk hr u z (hu.trans p.symm)⟩
  · rintro ⟨z,rfl,_⟩
    apply addWords
    intro s
    apply AddSubgroup.zsmul_mem
    rw [← weightFrame hk]
    exact generated hk B _

end BitWindows.Bits
