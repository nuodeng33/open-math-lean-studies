module

public import RankCompetition.NR01.ShadowOrientation

/-!
# Choosing an origin and an orientation on the 42 roots
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical ComplexConjugate
namespace RankCompetition.NR01.Odd

namespace Gon

theorem root_add (i j : Fin 42) : root (i+j) = root i * root j := by
  rw [root_power,root_power,root_power,← pow_add,Fin.val_add]
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (↑(42 : ℕ) : ℂ))
  have hz : z ^ 42 = 1 := by
    simpa [z] using (Complex.isPrimitiveRoot_exp 42 (by decide)).pow_eq_one
  change z ^ ((i.val+j.val) % 42) = z ^ (i.val+j.val)
  calc
    _ = z ^ ((i.val+j.val) % 42) * (z ^ 42) ^ ((i.val+j.val) / 42) := by
      rw [hz,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem root_neg (i : Fin 42) : root (-i) = conj (root i) := by
  apply mul_left_cancel₀ (nonzero (by decide : 0 < 42) (is_root i))
  rw [← root_add,add_neg_cancel,unit_conj (by decide : 0 < 42) (is_root i)]
  simp [root,ray]

theorem root_one : root (1 : Fin 42) = spin 42 := by
  rw [root_power]
  exact pow_one _

theorem root_step (i : Fin 42) : root (i+1) = spin 42 * root i := by
  rw [root_add,root_one,mul_comm]

end Gon

namespace Slice
variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Wheel
variable (C : Wheel W b) (F : FiveSlice W b) {x y : Points W b}

def shift (a : Fin 42) : Wheel W b where
  index := C.index.trans (Equiv.subRight a)
  proj := Gon.root (-a) • C.proj
  law := by
    intro z
    change Gon.root (-a) * C.proj z.val = Gon.root (C.index z - a)
    rw [C.law,sub_eq_add_neg,Gon.root_add,mul_comm]

def back : Wheel W b where
  index := C.index.trans (Equiv.neg _)
  proj := Complex.conjAe.toLinearMap.comp C.proj
  law := by
    intro z
    change conj (C.proj z.val) = Gon.root (-C.index z)
    rw [C.law,Gon.root_neg]

@[simp] theorem index_shift (a : Fin 42) (v : Points W b) :
    (C.shift a).index v = C.index v - a := rfl

@[simp] theorem index_back (v : Points W b) : C.back.index v = -C.index v := rfl

abbrev num (x : Points W b) : ℕ := (C.index x).val

theorem bound (x : Points W b) : C.num x < 42 := (C.index x).isLt

theorem num_inj : Function.Injective C.num :=
  fun _ _ h => C.index.injective (Fin.ext h)

theorem num_shift (a : Fin 42) (v : Points W b) :
    (C.shift a).num v = (C.num v + 42 - a.val) % 42 := by
  unfold num
  rw [index_shift,Fin.val_sub]
  congr 1
  omega

theorem num_back (v : Points W b) :
    C.back.num v = (42 - C.num v) % 42 := by
  unfold num
  rw [index_back,Fin.val_neg']

theorem spin_iff :
    C.proj y.val = Gon.spin 42 * C.proj x.val ↔ C.index y = C.index x + 1 := by
  rw [C.law,C.law,← Gon.root_step]
  exact (Gon.root_inj _).eq_iff

theorem adjacent (x y : Points W b)
    (h : C.index y = C.index x + 1) : x ≠ y := by
  intro e
  rw [e] at h
  have he := congrArg Fin.val h
  rw [Fin.val_add] at he
  change C.num y = (C.num y + 1) % 42 at he
  have := C.bound y
  omega

include F in
theorem step {x y : Points W b} (h : C.index y = C.index x + 1) : Linked x y := by
  have he := congrArg Fin.val h
  rw [Fin.val_add] at he
  change C.num y = (C.num x + 1) % 42 at he
  have := C.bound x
  by_cases e : C.num y < C.num x
  · have hl := C.consecutive F (empty_subset (active y.val)) (empty_subset (active x.val)) e
      (Or.inr (by intro z _; have := C.bound z; unfold num at *; omega))
    exact hl.reverse ((F.full.card _).trans (F.full.card _).symm)
  exact C.consecutive F (empty_subset (active x.val)) (empty_subset (active y.val))
    (by unfold num at *; omega) (Or.inl (by intro z _; unfold num at *; omega))

def picture {n : ℕ} (M : Picture n W b) : Picture 42 W b where
  space := M.space
  mass := M.mass
  proj := C.proj
  dir := M.dir
  mem := M.mem
  norm := M.norm
  marks := univ
  count := by rw [card_univ,F.full.size]
  root := by intro z _; rw [C.law,Gon.is_root]
  inj := by
    intro v _ w _ e
    rw [C.law,C.law] at e
    exact C.index.injective (Gon.root_inj _ e)

theorem circular {n : ℕ} (M : Picture n W b) : Circular (C.picture F M) := by
  intro x _
  let y := C.index.symm (C.index x + 1)
  have hy : C.index y = C.index x + 1 := C.index.apply_symm_apply _
  exact ⟨y,mem_univ _,C.step F hy,C.spin_iff.mpr hy⟩

theorem marked {n : ℕ} (M : Picture n W b) (P : Packet W b) : P.Marked (C.picture F M) :=
  fun _ _ => ⟨mem_univ _,fun _ _ => mem_univ _⟩

end Wheel
end Slice
end RankCompetition.NR01.Odd

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}

variable (C : Wheel W b)

theorem outside_center (hi : i ∈ P.L) (hk : k ∈ P.T) (hj : j ∈ P.L) :
    F.next (P.v i) k ≠ P.v j := by
  intro e
  exact F.omits (P.trans_active hi hk) (by rw [e]; exact P.trans_active hj hk)

theorem next_injective (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hk : k ∈ P.T) (hne : i ≠ j) :
    F.next (P.v i) k ≠ F.next (P.v j) k := by
  intro h
  have hpos := P.next_pos F hi hk
  rw [h] at hpos
  have hik : i ≠ k := fun e => (mem_sdiff.mp hk).2 (e ▸ hi)
  exact hpos.ne' (mem_active.mp (F.keeps (P.trans_active hj hk)
    (mem_active.mpr (P.v_zero hj (P.subset hi) hne)) hik))

theorem exterior_step (hi : i ∈ P.L) {z : Points W b} (hz : Linked (P.v i) z)
    (hnot : ∀ q ∈ P.L, z ≠ P.v q) :
    ∃ k ∈ P.T, F.next (P.v i) k = z := by
  obtain ⟨r,hr,hn,hk⟩ := hz
  have he := F.unique hr hn hk
  refine ⟨r,mem_sdiff.mpr ⟨?_,?_⟩,he⟩
  · rw [P.act _ hi] at hr
    exact (mem_erase.mp hr).2
  intro hl
  exact hnot r hl (he.symm.trans (P.same_simplex F hi hr hl))

include M in
theorem residue (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L) (hk : k ∈ P.T) :
    FortyTwo.test (C.num (P.v i)) (C.num (F.next (P.v i) k))
      (C.num (P.v j)) (C.num (F.next (P.v j) k))
      (C.num (P.v l)) (C.num (F.next (P.v l) k)) = true := by
  have h := P.transverse_det (C.picture F M) F (by decide) (C.marked F M P) hi hk hj hl
  apply FortyTwo.valid
  change chordDet (C.proj _) (C.proj _) (C.proj _) (C.proj _) (C.proj _) (C.proj _) = 0 at h
  simp only [C.law,Gon.root_power] at h
  exact h

theorem cross_face (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hne : i ≠ j) :
    ∃ S : Finset I, S.card = 3 ∧ S ⊆ active (P.v i).val ∧ S ⊆ active (P.v j).val ∧
      S ⊆ active (F.next (P.v i) k).val ∧ S ⊆ active (F.next (P.v j) k).val := by
  let S := ((P.U.erase i).erase j).erase k
  have hsub (l : I) (hl : l ∈ S) :
      l ∈ active (P.v i).val ∧ l ∈ active (P.v j).val ∧ l ≠ k := by
    obtain ⟨hne',hl'⟩ := mem_erase.mp hl
    obtain ⟨hne'',hlu⟩ := mem_erase.mp hl'
    rw [P.act _ hi,P.act _ hj]
    exact ⟨hlu,mem_erase.mpr ⟨hne'',(mem_erase.mp hlu).2⟩,hne'⟩
  refine ⟨S,?_,fun _ h => (hsub _ h).1,fun _ h => (hsub _ h).2.1,
    fun _ h => F.keeps (P.trans_active hi hk) (hsub _ h).1 (hsub _ h).2.2,
    fun _ h => F.keeps (P.trans_active hj hk) (hsub _ h).2.1 (hsub _ h).2.2⟩
  have hki : k ≠ i := fun e => (mem_sdiff.mp hk).2 (e.symm ▸ hi)
  have hkj : k ≠ j := fun e => (mem_sdiff.mp hk).2 (e.symm ▸ hj)
  have h1 := card_erase_add_one (P.subset hi)
  have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm,P.subset hj⟩ : j ∈ P.U.erase i)
  have h3 := card_erase_add_one (mem_erase.mpr ⟨hkj,mem_erase.mpr
    ⟨hki,(mem_sdiff.mp hk).1⟩⟩ : k ∈ (P.U.erase i).erase j)
  rw [P.big,F.full.dim] at h1
  unfold S
  omega

theorem reverse_order (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (h : C.num (P.v i) < C.num (P.v j))
    (hl : C.num (P.v j) < C.num (F.next (P.v i) k)) :
    C.num (F.next (P.v j) k) < C.num (F.next (P.v i) k) := by
  have hne : i ≠ j := fun e => h.ne (congrArg (fun a => C.num (P.v a)) e)
  obtain ⟨S,hs,h1,h2,h3,h4⟩ := P.cross_face F hi hj hk hne
  have hh := C.face_order F hs h1 h3 (F.linked (P.trans_active hi hk)) h2 h4 h hl
  exact lt_of_le_of_ne hh.2 (C.num_inj.ne (P.next_injective F hj hi hk hne.symm))

theorem better_step (hi : i ∈ P.L) (_hk : k ∈ P.T) {v : Points W b}
    (hv : P.T.erase k ⊆ active v.val) (f : (I → ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ a ∈ P.L, f (P.v a).val ≤ f (P.v i).val) (h : f (P.v i).val < f v.val) :
    f (P.v i).val < f (F.next (P.v i) k).val := by
  have hx : P.T.erase k ⊆ active (P.v i).val := fun _ hl =>
    P.trans_active hi (mem_erase.mp hl).2
  obtain ⟨l,hl,hn,he⟩ := F.improve hx hv f h
  by_cases e : l = k
  · exact e ▸ he
  have hL : l ∈ P.L := by
    by_contra h'
    rw [P.act _ hi] at hl
    exact hn (mem_erase.mpr ⟨e,mem_sdiff.mpr ⟨(mem_erase.mp hl).2,h'⟩⟩)
  rw [P.same_simplex F hi hl hL] at he
  exact ((hp _ hL).not_gt he).elim

theorem in_gap (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (h : C.index (P.v i) < C.index (P.v j))
    (hsep : ∀ a ∈ P.L, ¬(C.index (P.v i) < C.index (P.v a) ∧
      C.index (P.v a) < C.index (P.v j))) {v : Points W b}
    (hv : P.T.erase k ⊆ active v.val)
    (h1 : C.index (P.v i) < C.index v) (h2 : C.index v < C.index (P.v j)) :
    C.index (P.v i) < C.index (F.next (P.v i) k) ∧
      C.index (F.next (P.v i) k) < C.index (P.v j) ∧
    C.index (P.v i) < C.index (F.next (P.v j) k) ∧
      C.index (F.next (P.v j) k) < C.index (P.v j) := by
  obtain ⟨f,he,hu,hd⟩ := C.secant h
  have hu' (u : Points W b) (hn : ¬ (C.index (P.v i) < C.index u ∧ C.index u < C.index (P.v j))) :
      f u.val ≤ f (P.v i).val := by
    by_cases hi' : u = P.v i
    · exact hi'.symm ▸ le_rfl
    by_cases hj' : u = P.v j
    · rw [hj',he]
    have := C.index.injective.ne hi'
    have := C.index.injective.ne hj'
    exact (hd _ (by omega)).le
  have hmax : ∀ a ∈ P.L, f (P.v a).val ≤ f (P.v i).val :=
    fun a ha => hu' _ (hsep a ha)
  have hm := P.better_step F hi hk hv f hmax (hu _ h1 h2)
  have hn := P.better_step F hj hk hv f (he ▸ hmax)
    (by rw [← he]; exact hu _ h1 h2)
  rw [← he] at hn
  have hed (u : Points W b) (hh : f (P.v i).val < f u.val) :
      C.index (P.v i) < C.index u ∧ C.index u < C.index (P.v j) := by
    by_contra ht
    exact hh.not_ge (hu' _ ht)
  exact ⟨(hed _ hm).1,(hed _ hm).2,hed _ hn⟩

end Packet

end RankCompetition.NR01.Odd.Slice
