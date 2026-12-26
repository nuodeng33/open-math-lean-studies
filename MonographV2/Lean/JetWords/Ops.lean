import Mathlib.Algebra.Order.Ring.Abs
import JetWords.Bridge
namespace JetWords
variable {m : Layout}

theorem jet_entry {x : Jet m} (hx : x.Good) :
    |x.c| ≤ limit ∧ (∀ i, |x.a i| ≤ limit) ∧ (∀ i, |x.q i| ≤ limit) :=
  ⟨(Jet.bounds hx).1, fun i => (mass_entry x.a i).trans (Jet.bounds hx).2.1,
    fun i => (mass_entry x.q i).trans (Jet.bounds hx).2.2⟩

def addJet (x y : Jet m) : Jet m :=
  ⟨x.c + y.c, fun i => x.a i + y.a i, fun j => x.q j + y.q j⟩

def subJet (x y : Jet m) : Jet m :=
  ⟨x.c - y.c, fun i => x.a i - y.a i, fun j => x.q j - y.q j⟩

theorem add_small {a b : ℤ} (ha : |a| ≤ limit) (hb : |b| ≤ limit) :
    |a+b| < room :=
  (abs_add_le _ _).trans_lt ((add_le_add ha hb).trans_lt (by decide +kernel))

theorem sub_small {a b : ℤ} (ha : |a| ≤ limit) (hb : |b| ≤ limit) :
    |a-b| < room := by
  rw [sub_eq_add_neg]
  exact add_small ha (by rwa [abs_neg])

theorem plus_exact (hm : m.valid = true) {x y : Jet m} (hx : x.Good) (hy : y.Good) :
    plus m x.encode y.encode = (addJet x y).encode := by
  rw [← make_eq hm (addJet x y)
    (fun i => add_small ((jet_entry hx).2.1 i) ((jet_entry hy).2.1 i))
    (fun i => add_small ((jet_entry hx).2.2 i) ((jet_entry hy).2.2 i))]
  simp only [plus, Jet.encode, addJet, word_add]

theorem minus_exact (hm : m.valid = true) {x y : Jet m} (hx : x.Good) (hy : y.Good) :
    minus m x.encode y.encode = (subJet x y).encode := by
  rw [← make_eq hm (subJet x y)
    (fun i => sub_small ((jet_entry hx).2.1 i) ((jet_entry hy).2.1 i))
    (fun i => sub_small ((jet_entry hx).2.2 i) ((jet_entry hy).2.2 i))]
  simp only [minus, Jet.encode, subJet, word_sub]

def first (x y : Jet m) (i : X m) : ℤ := y.c*x.a i + x.c*y.a i
def second (x y : Jet m) (i : Y m) : ℤ :=
  2*(y.c*x.q i + x.c*y.q i) + outer y.a x.a i + outer x.a y.a i

def excess (x y : Jet m) : ℤ :=
  mass x.a * mass y.q + mass y.a * mass x.q + mass x.q * mass y.q

def budget (x y : Jet m) : ℤ :=
  excess x y / scale + (m.n : ℤ) + m.size + 2

def noise (i : Fin m.k) (r : ℤ) (j : Y m) : ℤ := if j = .inr i then r else 0

def mulJet (i : Fin m.k) (x y : Jet m) : Jet m :=
  ⟨x.c*y.c/scale, fun j => first x y j / scale,
    fun j => second x y j / 2^(precision+1) + noise (m:=m) i (budget x y) j⟩

theorem cap_product {a b : ℤ} (ha : |a| ≤ limit) (hb : |b| ≤ limit) :
    |a*b| ≤ limit * limit := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) (by decide)

theorem outer_small {x y : Jet m} (hx : x.Good) (hy : y.Good) (j : Y m) :
    |outer x.a y.a j| ≤ limit*limit := by
  rcases j with ⟨i,k⟩|u
  · exact cap_product ((jet_entry hx).2.1 i) ((jet_entry hy).2.1 k)
  · simp [outer,mul_self_nonneg]

theorem first_small {x y : Jet m} (hx : x.Good) (hy : y.Good) (j : X m) :
    |first x y j| ≤ 2*(limit*limit) := by
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (cap_product (jet_entry hy).1 ((jet_entry hx).2.1 j))
    (cap_product (jet_entry hx).1 ((jet_entry hy).2.1 j)))

theorem second_small {x y : Jet m} (hx : x.Good) (hy : y.Good) (j : Y m) :
    |second x y j| ≤ 6*(limit*limit) := by
  have h1 := cap_product (jet_entry hy).1 ((jet_entry hx).2.2 j)
  have h2 := cap_product (jet_entry hx).1 ((jet_entry hy).2.2 j)
  have h3 := outer_small hy hx j
  have h4 := outer_small hx hy j
  have h5 := (abs_add_le _ _).trans (add_le_add h1 h2)
  unfold second
  have h6 : |2*(y.c*x.q j+x.c*y.q j)| ≤ 2*(limit*limit+limit*limit) := by
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    exact mul_le_mul_of_nonneg_left h5 (by decide)
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h6 h3))
    h4)).trans (by decide +kernel)

theorem bound_floor {z d T : ℤ} (hz : |z| ≤ T) (hd : 0 < d) :
    |z/d| ≤ T := by
  have h0 := (abs_nonneg _).trans hz
  obtain ⟨l,u⟩ := abs_le.mp hz
  rw [abs_le, Int.le_ediv_iff_mul_le hd, ← Int.lt_add_one_iff (a:=z/d), Int.ediv_lt_iff_lt_mul hd]
  have d1 : 1 ≤ d := by omega
  exact ⟨(show -T * d ≤ -T by nlinarith).trans l,
    (lt_of_le_of_lt u (by omega : T < T+1)).trans_le (le_mul_of_one_le_right (by omega) d1)⟩

theorem excess_range {x y : Jet m} (hx : x.Good) (hy : y.Good) :
    0 ≤ excess x y ∧ excess x y ≤ 3*(limit*limit) := by
  have a := mass_nonneg x.a
  have b := mass_nonneg y.a
  have c := mass_nonneg x.q
  have d := mass_nonneg y.q
  have lim : 0 ≤ limit := by decide
  constructor
  · unfold excess
    positivity
  · obtain ⟨_,h₁,h₂⟩ := Jet.bounds hx
    obtain ⟨_,h₃,h₄⟩ := Jet.bounds hy
    exact (add_le_add (add_le_add (mul_le_mul h₁ h₄ d lim)
      (mul_le_mul h₃ h₂ c lim)) (mul_le_mul h₂ h₄ d lim)).trans (by decide +kernel)

theorem budget_range (hv : m.valid = true) {x y : Jet m} (hx : x.Good) (hy : y.Good) :
    0 ≤ budget x y ∧ budget x y ≤ 4*(limit*limit) := by
  obtain ⟨a,b⟩ := excess_range hx hy
  have hpos := Int.ediv_nonneg a (by decide : 0 ≤ scale)
  have upper := (Int.ediv_le_self scale a).trans b
  have hc := short_card hv
  rw [Fintype.card_fin] at hc
  rw [Layout.valid,decide_eq_true_eq] at hv
  have : 3*(limit*limit) + 32768 + 32768 + 2 ≤ 4*(limit*limit) := by decide +kernel
  unfold budget
  omega

theorem mulJet_small (hv : m.valid = true) {x y : Jet m} (hx : x.Good)
    (hy : y.Good) (i : Fin m.k) :
    (∀ j, |(mulJet i x y).a j| < room) ∧ (∀ j, |(mulJet i x y).q j| < room) := by
  constructor
  · intro j
    exact (bound_floor (first_small hx hy j) (by decide : 0 < scale)).trans_lt (by decide +kernel)
  · intro j
    have h1 := bound_floor (second_small hx hy j) (by decide : (0:ℤ) < 2^(precision+1))
    have hb := budget_range hv hx hy
    have h2 : |noise (m:=m) i (budget x y) j| ≤ 4*(limit*limit) := by
      unfold noise
      split
      · rw [abs_of_nonneg hb.1]; exact hb.2
      · rw [abs_zero]; decide
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_lt (by decide +kernel)

theorem first_word (e : X m → ℕ) (x y : Jet m) :
    word places e (first x y) = word places e x.a * y.c + word places e y.a * x.c := by
  unfold first
  rw [word_add,word_scale,word_scale,mul_comm y.c,mul_comm x.c]

theorem second_word (x y : Jet m) :
    word places (slot m) (second x y) =
      2*(x.encode.q*y.encode.c + y.encode.q*x.encode.c) +
        x.encode.a*y.encode.wide + y.encode.a*x.encode.wide := by
  unfold second
  rw [word_add,word_add,word_scale,word_add,word_scale,word_scale,
    word_outer,word_outer]
  dsimp only [Jet.encode]
  ring

theorem times_exact (hv : m.valid = true) {x y : Jet m} (hx : x.Good)
    (hy : y.Good) (i : Fin m.k) :
    times m i.val x.encode y.encode = (mulJet i x y).encode := by
  have small := mulJet_small hv hx hy i
  have hn : 0 < m.n := by unfold Layout.valid at hv; exact (of_decide_eq_true hv).1
  have h₁ (j : X m) : |first x y j| < room :=
    (first_small hx hy j).trans_lt (by decide +kernel)
  have h₂ (j : Y m) : |second x y j| < room :=
    (second_small hx hy j).trans_lt (by decide +kernel)
  rw [← make_eq hv _ small.1 small.2, times]
  have ha : cut precision m.short (x.encode.a*y.encode.c+y.encode.a*x.encode.c) =
      word places Fin.val (mulJet i x y).a := by
    rw [short_eq]
    simpa only [first_word, Jet.encode, mulJet, scale] using cut_exact Fin.val_injective
      (by decide : precision ≤ bias) (first x y) h₁
  have hw : cut precision m.tall (x.encode.wide*y.encode.c+y.encode.wide*x.encode.c) =
      word places (wideIndex m) (mulJet i x y).a := by
    rw [tall_eq hn]
    simpa only [first_word, Jet.encode, mulJet, scale] using cut_exact (inject_wide hn)
      (by decide : precision ≤ bias) (first x y) h₁
  rw [ha,hw,long_eq]
  have hu := cut_exact (inject_slot m) (by decide : precision+1 ≤ bias) (second x y) h₂
  rw [second_word] at hu
  rw [hu]
  simp only [mulJet, noise, word_add, single_eq, slot_tail]
  rfl

#print axioms times_exact
end JetWords
