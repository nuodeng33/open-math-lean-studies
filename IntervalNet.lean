module

public import StrictDecision
public import RationalBox

@[expose] public section

/-! Exact arithmetic enclosures for the actual network and the simultaneous
update. The chosen mask is validated separately before every transition. -/
open Filter
open scoped Topology
namespace MAIS.CoinLine.Cert
open Box
abbrev Row := Box × Box × Box × Box
abbrev State (m : ℕ) := Fin m → Row
abbrev Input := ℚ × ℚ
variable {m L : ℕ} {η : ℝ} {S : Net m} {B : State m} {U : ℕ → State m}

def realPoint (x : Input) : Point := (x.1,x.2)
def data (i : Fin L) : Input := (i.val,L)
def proxy (L : ℕ) : Input := (((L+1)/2 : ℕ),0)

@[simp] theorem data_real (i : Fin L) : realPoint (data i) = train i := by simp [realPoint,data,train]
@[simp] theorem probe_real (L : ℕ) : realPoint (proxy L) = probe L := by simp [realPoint,proxy,probe]

def HoldsNet (B : State m) (S : Net m) : Prop :=
  ∀ j, (B j).1.Holds (S j).1 ∧ (B j).2.1.Holds (S j).2.1 ∧
    (B j).2.2.1.Holds (S j).2.2.1 ∧ (B j).2.2.2.Holds (S j).2.2.2
def NarrowsNet (U : ℕ → State m) (S : Net m) : Prop :=
  ∀ j, Narrows (fun n => (U n j).1) (S j).1 ∧ Narrows (fun n => (U n j).2.1) (S j).2.1 ∧
    Narrows (fun n => (U n j).2.2.1) (S j).2.2.1 ∧ Narrows (fun n => (U n j).2.2.2) (S j).2.2.2

def gBox (u : Row) (x : Input) : Box :=
  (u.2.1.plus (u.2.2.1.times (const x.1))).plus (u.2.2.2.times (const x.2))
def fBox (B : State m) (x : Input) : Box :=
  Box.sum Finset.univ fun j => (B j).1.times (gBox (B j) x).relu
def bBox (n : ℕ) (B : State m) (i : Fin L) : Box :=
  (const (1 / (L : ℚ))).times ((fBox B (data i)).logi n)

theorem HoldsNet.gate (h : HoldsNet B S) (j : Fin m) (x : Input) :
    (gBox (B j) x).Holds (CoinLine.gate (S j).2 (realPoint x)) :=
  ((h j).2.1.plus ((h j).2.2.1.times (holds_const x.1))).plus
    ((h j).2.2.2.times (holds_const x.2))

theorem NarrowsNet.gate (h : NarrowsNet U S) (j : Fin m) (x : Input) :
    Narrows (fun n => gBox (U n j) x) (CoinLine.gate (S j).2 (realPoint x)) :=
  ((h j).2.1.plus ((h j).2.2.1.times (narrows_const x.1))).plus
    ((h j).2.2.2.times (narrows_const x.2))

theorem HoldsNet.out (h : HoldsNet B S) (x : Input) :
    (fBox B x).Holds (f S (realPoint x)) :=
  holds_sum _ fun j _ => (h j).1.times (h.gate j x).relu

theorem NarrowsNet.out (h : NarrowsNet U S) (x : Input) :
    Narrows (fun n => fBox (U n) x) (f S (realPoint x)) :=
  narrows_sum _ fun j _ => (h j).1.times (h.gate j x).relu

theorem beta_split (S : Net m) (i : Fin L) :
    beta S i = ((1 / (L : ℚ) : ℚ) : ℝ) * Smooth.residual (f S (realPoint (data i))) := by
  simp [beta,Smooth.residual,div_eq_mul_inv,mul_comm]

theorem HoldsNet.beta (h : HoldsNet B S) (i : Fin L) (n : ℕ) :
    (bBox n B i).Holds (CoinLine.beta S i) := by
  rw [beta_split]
  exact (holds_const _).times ((h.out (data i)).logi n)

theorem NarrowsNet.beta (h : NarrowsNet U S) (i : Fin L) :
    Narrows (fun n => bBox n (U n) i) (CoinLine.beta S i) := by
  rw [beta_split]
  exact (narrows_const _).times (h.out (data i)).logi

def advance (n : ℕ) (H : Box) (B : State m) (K : Chamber.Pattern m (Fin L)) : State m :=
  fun j =>
    let u := B j
    let w := H.times u.1
    (u.1.plus (H.times (Box.sum (K j) fun i => (bBox n B i).times (gBox u (data i)))),
     u.2.1.plus (w.times (Box.sum (K j) fun i => bBox n B i)),
     u.2.2.1.plus (w.times (Box.sum (K j) fun i => (bBox n B i).times (const (data i).1))),
     u.2.2.2.plus (w.times (Box.sum (K j) fun i => (bBox n B i).times (const (data i).2))))

noncomputable def pattern (L : ℕ) (S : Net m) : Chamber.Pattern m (Fin L) := fun j => mask L (S j).2

theorem HoldsNet.advance {H : Box} (h : HoldsNet B S) (hh : H.Holds η) (n L : ℕ) :
    HoldsNet (Cert.advance n H B (pattern L S)) (step L η S) := by
  intro j
  have hw := hh.times (h j).1
  have hg (i : Fin L) : (gBox (B j) (data i)).Holds (z (S j).2 i) := by
    simpa only [z,data_real] using h.gate j (data i)
  have hc (i : Fin L) : (const (data i).1).Holds (train i).1 ∧
      (const (data i).2).Holds (train i).2 := by
    rw [← data_real]
    exact ⟨holds_const _,holds_const _⟩
  exact ⟨(h j).1.plus (hh.times (holds_sum _ fun i _ => (h.beta i n).times (hg i))),
    (h j).2.1.plus (hw.times (holds_sum _ fun i _ => h.beta i n)),
    (h j).2.2.1.plus (hw.times (holds_sum _ fun i _ => (h.beta i n).times (hc i).1)),
    (h j).2.2.2.plus (hw.times (holds_sum _ fun i _ => (h.beta i n).times (hc i).2))⟩

theorem NarrowsNet.advance {H : ℕ → Box} (h : NarrowsNet U S) (hh : Narrows H η) (L : ℕ) :
    NarrowsNet (fun n => Cert.advance n (H n) (U n) (pattern L S)) (step L η S) := by
  intro j
  have hw := hh.times (h j).1
  have hg (i : Fin L) : Narrows (fun n => gBox (U n j) (data i)) (z (S j).2 i) := by
    simpa only [z,data_real] using h.gate j (data i)
  have hc (i : Fin L) : Narrows (fun _ => const (data i).1) (train i).1 ∧
      Narrows (fun _ => const (data i).2) (train i).2 := by
    rw [← data_real]
    exact ⟨narrows_const _,narrows_const _⟩
  exact ⟨(h j).1.plus (hh.times (narrows_sum _ fun i _ => (h.beta i).times (hg i))),
    (h j).2.1.plus (hw.times (narrows_sum _ fun i _ => h.beta i)),
    (h j).2.2.1.plus (hw.times (narrows_sum _ fun i _ => (h.beta i).times (hc i).1)),
    (h j).2.2.2.plus (hw.times (narrows_sum _ fun i _ => (h.beta i).times (hc i).2))⟩

def chosen (L : ℕ) (B : State m) : Chamber.Pattern m (Fin L) :=
  fun j => Finset.univ.filter fun i => 0 < (gBox (B j) (data i)).l

def clear (L : ℕ) (B : State m) : Bool :=
  decide (∀ j (i : Fin L), 0 < (gBox (B j) (data i)).l ∨ (gBox (B j) (data i)).r < 0)

theorem Box.Holds.pos {a : Box} {x : ℝ} (hx : a.Holds x) (hp : 0 < a.l) : 0 < x :=
  lt_of_lt_of_le (by exact_mod_cast hp) hx.1

theorem Box.Holds.neg {a : Box} {x : ℝ} (hx : a.Holds x) (hp : a.r < 0) : x < 0 :=
  lt_of_le_of_lt hx.2 (by exact_mod_cast hp)

theorem HoldsNet.chosen (h : HoldsNet B S) (hc : clear L B = true) :
    Cert.chosen L B = pattern L S := by
  funext j
  ext i
  have hg : (gBox (B j) (data i)).Holds (z (S j).2 i) := by
    simpa only [z,data_real] using h.gate j (data i)
  simp only [Cert.chosen,Finset.mem_filter,Finset.mem_univ,true_and,pattern,mem_mask]
  refine ⟨hg.pos,fun hz => ?_⟩
  unfold clear at hc
  exact (of_decide_eq_true hc j i).resolve_right fun he => hz.not_ge (hg.neg he).le

theorem NarrowsNet.clear (h : NarrowsNet U S) (hz : ∀ j (i : Fin L), z (S j).2 i ≠ 0) :
    ∀ᶠ n in atTop, Cert.clear L (U n) = true := by
  simp only [Cert.clear,decide_eq_true_eq]
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro i
  have hg : Narrows (fun n => gBox (U n j) (data i)) (z (S j).2 i) := by
    simpa only [z,data_real] using h.gate j (data i)
  rcases lt_or_gt_of_ne (hz j i) with hn|hp
  · exact (hg.neg hn).mono (fun _ hh => Or.inr hh)
  · exact (hg.pos hp).mono (fun _ hh => Or.inl hh)

#print axioms HoldsNet.advance
#print axioms NarrowsNet.advance
end MAIS.CoinLine.Cert
