module

public import RankCompetition.NR01.TransferNineSigns
public import Mathlib.Data.Fin.Tuple.Sort

/-! Relabel the fixed coordinate as the last coordinate,
using the other eight indices in nondecreasing slope
order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b : Vector} {l : Label}

lemma ordered (l : Label) (f : Vector) : ∃ e : Equiv.Perm Label, e 8 = l ∧
    Monotone (fun i : Fin 8 => f (e i.castSucc)) := by
  let a := Equiv.swap (8:Label) l
  let p := Tuple.sort (fun i : Fin 8 => f (a i.castSucc))
  let u : Label → Label := fun i => if h : i.val < 8 then (p ⟨i.val,h⟩).castSucc else 8
  have hu : Function.Injective u := by
    intro i j he
    unfold u at he
    split at he <;> split at he
    · exact Fin.ext (congrArg (@Fin.val 8) (p.injective (Fin.castSucc_injective _ he)))
    · exact False.elim (Fin.castSucc_ne_last _ he)
    · exact False.elim (Fin.castSucc_ne_last _ he.symm)
    apply Fin.ext
    omega
  let e := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu)
  refine ⟨e.trans a,?_,?_⟩
  · change Equiv.swap (8:Label) l 8 = l
    rw [Equiv.swap_apply_left]
  have hh : (fun i : Fin 8 => f ((e.trans a) i.castSucc)) =
      (fun i : Fin 8 => f (a i.castSucc)) ∘ p := by
    funext i
    change f (a (u i.castSucc)) = f (a (p i).castSucc)
    simp [u]
  rw [hh]
  exact Tuple.monotone_sort _

def mask (e : Equiv.Perm Label) (v : Points W b) := (liveSet v).image e.symm

lemma mem_mask {e : Equiv.Perm Label} {v : Points W b} {i : Label} :
    i ∈ mask e v ↔ e i ∈ liveSet v := by
  simp [mask,Equiv.symm_apply_eq]

lemma mask_size (e : Equiv.Perm Label) {v : Points W b}
    (hv : BasisSet W (active v.val)) (hd : finrank ℝ W = 5) : (mask e v).card = 4 := by
  rw [mask,card_image_of_injective _ e.symm.injective,liveSet,card_compl,Fintype.card_fin,hv.card,hd]

lemma mask_inj (e : Equiv.Perm Label) : Function.Injective (fun v : Points W b => mask e v) := by
  intro x y h
  have hh : active x.val = active y.val :=
    compl_injective ((Finset.image_injective e.symm.injective) h)
  exact Subtype.ext (x.property.unique y.property.1.1 hh.le)

def Ordered (W : Submodule ℝ Vector) (b : Vector) (e : Equiv.Perm Label)
    (s : Fin 8 → Bool) :=
  ∀ v : Points W b, ∀ i j k : Fin 8, i < j → j < k →
    mask e v = {8,i.castSucc,j.castSucc,k.castSucc} → s i ≠ s j ∧ s j ≠ s k

theorem chart_order (C : Chart W b l) {e : Equiv.Perm Label} (he : e 8 = l)
    (hm : Monotone (fun i : Fin 8 => C.slope (e i.castSucc)))
    (hs : ∀ v : Points W b, BasisSet W (active v.val)) :
    Ordered W b e (fun i => decide (0 < C.x (e i.castSucc))) := by
  intro v i j k hij hjk hv
  have hh : liveSet v = {l,e i.castSucc,e j.castSucc,e k.castSucc} := by
    have ht := congrArg (Finset.image e) hv
    simpa [mask,image_image,Function.comp_def,he] using ht
  have hn {a c : Fin 8} (h : a < c) : e a.castSucc ≠ e c.castSucc :=
    fun he => h.ne (Fin.castSucc_injective _ (e.injective he))
  rcases C.pattern (hs v) hh (hn hij) (hn (hij.trans hjk)) (hn hjk) (hm hij.le) (hm hjk.le)
    with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · simp [ha,hb.not_gt,hc]
  simp [ha.not_gt,hb,hc.not_gt]

end RankCompetition.NR01.Odd.Nine
