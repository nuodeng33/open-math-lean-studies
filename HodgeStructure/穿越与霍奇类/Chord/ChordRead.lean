import ChordErase
import Mathlib.Tactic.Abel

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d : ℕ} {c : ℤ}

def build (m h d : ℕ) (c : ℤ) :=
    Submodule.span ℤ {T : Row d | small m h c T}

theorem three (h1 : 0 < d) {T : Row d} (ht : balanced m h c T)
    (hr : zeroRead m T) :
    ∃ P Q R : Row d, small m h c P ∧ small m h c Q ∧ small m h c R ∧ T = P+Q+R := by
  obtain ⟨P,Q,hp,hq,he⟩ := decomposition (h := h) (c := c) h1 hr
  refine ⟨P,Q,T-P-Q,hp,hq,⟨subtract (subtract ht hp.1) hq.1,none,?_⟩,?_⟩
  · rw [Pi.sub_apply,Pi.sub_apply,←he,add_sub_cancel_left,sub_self]
  · abel

def screen (m : ℕ) (d : ℕ) : Submodule ℤ (Row d) where
  carrier := {T | zeroRead m T}
  zero_mem' := by simp [zeroRead]
  add_mem' := by
    intro a b ha hb
    change (m : ℤ) ∣ ((a+b) none).eval (-1)
    rw [Pi.add_apply,eval_add]
    exact dvd_add ha hb
  smul_mem' := by
    intro r a ha
    change (m : ℤ) ∣ ((r • a) none).eval (-1)
    rw [Pi.smul_apply,eval_smul,smul_eq_mul]
    exact dvd_mul_of_dvd_right ha _

theorem all_small (hm : 0 < m) (ho : Odd h) (hd : m^d ∣ h) (c : ℤ) :
    build m h d c ≤ screen m d := Submodule.span_le.mpr fun _ ht =>
  small_read hm ho hd ht

theorem exact_screen (hm : 0 < m) (ho : Odd h) (hd : m^d ∣ h) (h1 : 0 < d)
    {T : Row d} (ht : balanced m h c T) :
    T ∈ build m h d c ↔ zeroRead m T := by
  refine ⟨fun ha => all_small hm ho hd c ha, fun hr => ?_⟩
  obtain ⟨P,Q,R,hp,hq,hg,rfl⟩ := three h1 ht hr
  have hk : ∀ U : Row d, small m h c U → U ∈ build m h d c :=
    fun _ hu => Submodule.subset_span hu
  exact (build m h d c).add_mem ((build m h d c).add_mem (hk P hp) (hk Q hq)) (hk R hg)

end
end CycleRead
