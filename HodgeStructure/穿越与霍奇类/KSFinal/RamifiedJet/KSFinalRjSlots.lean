import KSFinalRjMinimum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K V : Type*} [Field K] {E H e q D : ℕ}

def listMenu {ι : Type*} (f : ι → ℕ × ℕ) : Menu := Set.range f

def Fits {ι : Type*} (E H : ℕ) (cap : ι → ℕ) : Prop :=
  ∃ group : ι → Finset ℕ,
    (∀ i, ∀ a ∈ group i, TopHalf E a) ∧
    (∀ a, TopHalf E a → ∃ i, a ∈ group i) ∧
    (∀ i, (group i).lcm id * H ≤ cap i)

theorem fits_of_menu {ι : Type*} {cap : ι → ℕ} {f : ι → ℕ × ℕ}
    (hp : Positive (listMenu f)) (hc : ∀ i, (f i).2 ≤ cap i)
    (hh : Hits (listMenu f) E) (hs : Safe (listMenu f) H) :
    Fits E H cap := by
  classical
  let g := fun i => (Finset.range (E+1)).filter (fun a => TopHalf E a ∧ a ∣ (f i).1)
  refine ⟨g,fun i a ha => (Finset.mem_filter.mp ha).2.1,?_,?_⟩
  · intro a ha
    obtain ⟨e,q,⟨i,hi⟩,hd⟩ := hh a (by unfold TopHalf at ha; omega) ha.1
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha.1),
      ha,by rw [hi]; exact hd⟩⟩
  · intro i
    have hi : ((f i).1,(f i).2) ∈ listMenu f := ⟨i,rfl⟩
    have hd : (g i).lcm id ∣ (f i).1 := Finset.lcm_dvd
      (fun a ha => (Finset.mem_filter.mp ha).2.2)
    have hl := Nat.le_of_dvd (hp _ _ hi) hd
    exact (Nat.mul_le_mul_right H hl).trans ((hs _ _ hi).trans (hc i))

theorem menu_of_fits {ι : Type*} {cap : ι → ℕ} (hf : Fits E H cap) :
    ∃ f : ι → ℕ × ℕ, Positive (listMenu f) ∧ (∀ i, (f i).2 ≤ cap i) ∧
      Hits (listMenu f) E ∧ Safe (listMenu f) H := by
  obtain ⟨g,hg,hu,hc⟩ := hf
  let e := fun i => (g i).lcm id
  let f := fun i => (e i,e i * H)
  have hpos : ∀ i, 0 < e i := by
    intro i
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro a ha
    have hh := (hg i a ha).2
    change a ≠ 0
    omega
  have hit : Hits (listMenu f) E := by
    intro a ha he
    obtain ⟨b,hb,hd⟩ := top_multiple ha he
    obtain ⟨i,hi⟩ := hu _ hb
    have hu' : b ∣ e i := Finset.dvd_lcm hi
    exact ⟨e i,e i * H,⟨i,rfl⟩,hd.trans hu'⟩
  refine ⟨f,?_,hc,hit,?_⟩
  · rintro a q ⟨i,hi⟩
    have hi' : e i = a := congrArg Prod.fst hi
    rw [← hi']
    exact hpos i
  · rintro a q ⟨i,hi⟩
    have hi' : e i = a := congrArg Prod.fst hi
    have hi'' : e i * H = q := congrArg Prod.snd hi
    rw [← hi',hi'']

end RamifiedJet
end
end KSFinal
