import ParityHeaderCert
import ParityHeaderEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! A small dyadic width hint and exact integer arithmetic. The hint only
chooses the granularity. The kernel validates the actual resulting bounds. -/
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
set_option maxRecDepth 4096

def widths : ℕ :=
  2410312424956817252046908082219664664251518515569870589945220751675272052119290051565202465071751535292747942262346044933659245435197190441235988838275483015726290991581662001218383722211678336749643701247703177712891861776350532413660074173329070694238645919585368746527033276874285577391223738887044343903818129800057948915866208720277018889015688105419902178290061464901965572188061455554104833065424656204117582494225508148525631063570935356177480142435286399

def width (p c n : ℕ) := 2 ^ ((widths / (8^((31*p+c+31*n)%512)))%8)

def make (s : Bool) (p c n a m : ℕ) : NeutralStrip :=
  let z : NeutralStrip := ⟨a,m,0,0⟩
  let lo := Smin p c (lower s p c n) (upper s p c n) z
  let hi := Smax p c (lower s p c n) (upper s p c n) z
  if s then ⟨a,m,hi/denom c+1,lo/denom c+1⟩ else ⟨a,m,-((-lo)/denom c)-1,-((-hi)/denom c)-1⟩

def tab (s : Bool) (p c n w : ℕ) : ℕ → ℕ → List NeutralStrip
  | 0, _ => []
  | b+1, a =>
    if a<827 then
      let m := min w (827-a)
      make s p c n a m :: tab s p c n w b (a+m)
    else []

def grid (s : Bool) (p c n : ℕ) := tab s p c n (width p c n) 826 1

def test (s : Bool) (p c n : ℕ) : Bool :=
  let T := grid s p c n
  decide (n<827) && (decide
    (2*308947*shape p c < 762364076*top2 s p c n+308947*(T.map (stripLower2 p c s)).sum) ||
    decide (762364076*top2 s p c n+308947*(T.map (stripUpper2 p c s)).sum < -(2*308947*shape p c)))

private theorem floor_bound (x : ℤ) {d : ℤ} (hd : 0<d) :
    (x/d)*d ≤ x ∧ x < (x/d+1)*d := by
  have he := Int.emod_add_mul_ediv x d
  rw [mul_comm d] at he
  have hm := Int.emod_lt_of_pos x hd
  exact ⟨Int.ediv_mul_le x (ne_of_gt hd),by rw [add_mul,one_mul];omega⟩

theorem make_tight {p c n : ℕ} {s : Bool} (hc : 0<denom c) (a m : ℕ) :
    Tight s p c n (make s p c n a m) := by
  let z : NeutralStrip := ⟨a,m,0,0⟩
  let lo := Smin p c (lower s p c n) (upper s p c n) z
  let hi := Smax p c (lower s p c n) (upper s p c n) z
  by_cases hs : s=true
  · simp only [Tight,make,if_pos hs]
    change hi < (hi/denom c+1)*denom c ∧ (lo/denom c+1-1)*denom c≤lo
    rw [add_sub_cancel_right]
    exact ⟨(floor_bound hi hc).2,(floor_bound lo hc).1⟩
  · simp only [Tight,make,if_neg hs]
    change (-((-lo)/denom c)-1)*denom c < lo ∧ hi ≤ (-((-hi)/denom c)-1+1)*denom c
    rw [sub_add_cancel]
    constructor
    · linarith only [(floor_bound (-lo) hc).2]
    · linarith only [(floor_bound (-hi) hc).1]

theorem tab_sound {s : Bool} {w p c n a b : ℕ} (hw : 0<w) (hc : 0<denom c)
    (ha : a≤827) (hb : 827≤a+b) :
    Tiled a (tab s p c n w b a) ∧ ∀ z∈tab s p c n w b a,Tight s p c n z := by
  induction b generalizing a with
  | zero => simp [tab,Tiled,show a=827 by omega]
  | succ b ih =>
    by_cases hl : a<827
    · let m := min w (827-a)
      have hm : 0<m := by unfold m;omega
      have h1 : a+m ≤ 827 := by unfold m;omega
      have h2 : 827≤a+m+b := by omega
      obtain ⟨ht,hz⟩ := ih h1 h2
      have hx : (make s p c n a m).a=a ∧ (make s p c n a m).m=m := by
        unfold make; split <;> exact ⟨rfl,rfl⟩
      rw [tab,if_pos hl]
      refine ⟨?_,?_⟩
      · change Tiled a (make s p c n a m :: tab s p c n w b (a+m))
        rw [Tiled,hx.1,hx.2]
        exact ⟨rfl,hm,ht⟩
      · intro z hh
        rcases List.mem_cons.mp hh with rfl|h
        · exact make_tight hc _ _
        · exact hz z h
    · simp [tab,hl,Tiled,show a=827 by omega]

theorem table_ok {s : Bool} {p c n : ℕ} (H : Candidate s p c n)
    (h : test s p c n=true) : n<827 ∧ ∃ table : List NeutralStrip, TableCert s p c n table := by
  have hc : 0<denom c := mul_pos (by have := H.hc; omega) (by have := H.hc';omega)
  obtain ⟨ht,hz⟩ := tab_sound (s:=s) (p:=p) (n:=n) (w:=width p c n)
    (a:=1) (b:=826) (by unfold width; positivity) hc (by decide) (by decide)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  exact ⟨h.1,grid s p c n,ht,hz,h.2⟩

#print axioms table_ok

end MAIS.CoinLine.Parity.SingleTail.Neutral
