module

public import StructureCompetition.PencilSelection.WeakDrops

/-!
# Exact form of the mixed sixteen, twenty and twenty-four history

PAIR-OBSTRUCTION.md §3, equation (2). Both upper and lower
quartic multipliers are independent centered inputs. The shift of
the twenty by the sixteen gives an unrestricted real coefficient.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure MixedShape (F G H S Q L : ℝ[X]) (γ b : ℝ) : Prop where
  octic : MonicBlock 2 H
  top : MonicBlock 4 S
  square : S-H*H ∈ alignedRows 2 0
  lower : MonicBlock 1 Q
  upper : MonicBlock 1 L
  low : G-S*Q ∈ alignedRows 3 0
  high : F-G*L-S*(C γ*L+C b) ∈ alignedRows 3 0

variable {U V : Reg} {F G H S Q L p q : ℝ[X]}

theorem SixteenModel.low_twenty (h : SixteenModel U V H S)
    (hp : p ∈ V) (hq : q ∈ early) (hg : G ∈ augment V (p*q)) (ht : G.coeff 20 = 1) :
    ∃ Q, MonicBlock 1 Q ∧ G-S*Q ∈ alignedRows 3 0 := by
  obtain ⟨a,ha,c,hc⟩ := h.decompose hp
  obtain ⟨v,hv,b,he⟩ := mem_augment.mp hg
  obtain ⟨z,hz,d,hd⟩ := h.decompose hv
  let Q := C d+C (b*c)*q
  have hq' : q ∈ alignedRows 1 0 := by rwa [aligned_one]
  have hm : Q ∈ alignedRows 1 0 := by
    rw [aligned_one]
    exact early.add_mem (by simpa using mul_C_mem d early_one) (mul_C_mem _ hq)
  have hs : G-S*Q ∈ alignedRows 3 0 := by
    have hu := aligned_mul (i := 2) (j := 1) (by decide) (by decide) (h.lower ha) hq'
    convert (alignedRows 3 0).add_mem (aligned_mono (i := 2) (j := 3) (by decide)
      (h.lower hz)) (mul_C_mem b hu) using 1
    unfold Q
    rw [← he,hc,hd,smul_eq_C_mul,map_mul]
    ring
  have heq := coeff_eq_zero_of_natDegree_lt ((aligned_bound 3 0 _ hs).trans_lt
    (by decide : 4*3 < 20))
  rw [coeff_sub,ht,show 20=16+4 from rfl,
    coeff_mul_add_eq_of_natDegree_le h.top.degree.le (aligned_iff.mp hm).1,h.top.2,one_mul] at heq
  exact ⟨Q,⟨hm,(sub_eq_zero.mp heq).symm⟩,hs⟩

theorem SixteenModel.upper_shape (h : SixteenModel U V H S)
    (hs : StandardPair F G) (hl : L ∈ early) {u v : ℝ[X]} (hu : u ∈ V) (hv : v ∈ V)
    (he : F = (G+u)*L+v) :
    MonicBlock 1 L ∧ ∃ γ b : ℝ, F-G*L-S*(C γ*L+C b) ∈ alignedRows 3 0 := by
  have hm : L ∈ alignedRows 1 0 := by rwa [aligned_one]
  have hU := (aligned_iff.mp (h.upper hu)).1
  have hV := (aligned_iff.mp (h.upper hv)).1
  have hh : (G+u).natDegree ≤ 20 :=
    (natDegree_add_le _ _).trans (max_le hs.deg2.le (hU.trans (by decide)))
  have ht := hs.topF
  rw [he,coeff_add,coeff_eq_zero_of_natDegree_lt (hV.trans_lt (by decide : 4*4 < 24)),
    show 24=20+4 from rfl,coeff_mul_add_eq_of_natDegree_le hh (aligned_iff.mp hm).1,
    coeff_add,coeff_eq_zero_of_natDegree_lt (hU.trans_lt (by decide : 4*4 < 20)),
    hs.topG,add_zero,add_zero,one_mul] at ht
  obtain ⟨a,ha,γ,hγ⟩ := h.decompose hu
  obtain ⟨z,hz,b,hb⟩ := h.decompose hv
  refine ⟨⟨hm,ht⟩,γ,b,?_⟩
  convert (alignedRows 3 0).add_mem
    (aligned_mul (i := 2) (j := 1) (by decide) (by decide) (h.lower ha) hm)
    (aligned_mono (i := 2) (j := 3) (by decide) (h.lower hz)) using 1
  rw [he,hγ,hb]
  ring

theorem SixPair.mixed {A : SixPair V} (ht : A.prefixData.T.height = 16)
    (hd : A.serial) (hf : F ∈ A.output) (hg : G ∈ A.output)
    (hs : StandardPair F G) (hc : F.coeff 23 = 0) :
    ∃ H S Q L γ b, MixedShape F G H S Q L γ b := by
  have hz := (A.center (by omega) hf hg hs hc).1
  obtain ⟨H,h⟩ := A.prefixData.mean_octic ht hz
  have he := A.prefixData.second_eq hd.2.2.1 hz
  have hg' : G ∈ augment V A.fifth := (A.fifth_swap hd hg hs.deg2).symm ▸ new_mem V G
  have low : ∃ Q, MonicBlock 1 Q ∧ G- (monicAt 16 A.prefixData.T.gen)*Q ∈ alignedRows 3 0 := by
    rcases A.fifth_shape with ⟨_,h₁|h₁|⟨_,h₁⟩⟩|h₁
    · exact False.elim (by have := h₁.1; omega)
    · exact False.elim (by have := h₁.1; omega)
    · rcases h₁ with h₁|h₁
      · have hq := (A.prefixData.quartic A.b h₁.2).2
        rw [he] at hq
        exact h.low_twenty A.a hq hg' hs.topG
      have hp := (A.prefixData.quartic A.a h₁.1).2
      rw [he] at hp
      rw [SixPair.fifth,mul_comm A.fifthLeft] at hg'
      exact h.low_twenty A.b hp hg' hs.topG
    exact False.elim (by have := h₁.1; have := hd.1; omega)
  obtain ⟨Q,hQ,hq⟩ := low
  obtain ⟨L,hL,u,hu,v,hv,hf'⟩ := A.serial_form hd hf hg hs.deg2
  rw [he] at hL
  obtain ⟨hl,γ,b,hb⟩ := h.upper_shape hs hL hu hv hf'
  exact ⟨H,_,Q,L,γ,b,h.octic,h.top,h.square,hQ,hl,hq,hb⟩

end
end StructureCompetition.PencilSelection
