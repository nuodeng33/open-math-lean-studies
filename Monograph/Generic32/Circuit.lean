module

public import MatrixCertificates.MultiplicationOcticSection
public import MatrixCertificates.MultiplicationRank32Coefficients

@[expose] public section

/-! Exact linear algebra used in the seven-coordinate inverse of the centered
product20 chart. Polynomial coefficients remain real throughout. -/
namespace MultiplicationBudget.Degree32BLinear
open Polynomial MultiplicationBudget.Normal
noncomputable section


/-- Equi-degree leading coefficients must already have been normalized to one.
The input order is highest pivot degree first. -/
def peel : List ℝ[X] → ℝ[X] → List ℝ × ℝ[X]
  | [], p => ([], p)
  | f :: tail, p =>
    let a := p.coeff f.natDegree
    let rest := peel tail (p - a • f)
    (a :: rest.1, rest.2)

theorem peel_identity (fs : List ℝ[X]) (p : ℝ[X]) :
    p = linearPart fs (peel fs p).1 + (peel fs p).2 := by
  induction fs generalizing p with
  | nil => simp [peel, linearPart]
  | cons f fs ih =>
    simp only [peel, linearPart]
    rw [add_assoc, ← ih]; abel

/-- Sufficient echelon conditions, including the empty basis. -/
def Echelon : List ℝ[X] → Prop
  | [] => True
  | f :: tail => f.Monic ∧ (∀ g ∈ tail, g.natDegree < f.natDegree) ∧ Echelon tail

theorem linearPart_high (fs : List ℝ[X]) (cs : List ℝ) (j : ℕ)
    (h : ∀ f ∈ fs, f.natDegree < j) : (linearPart fs cs).coeff j = 0 := by
  induction fs generalizing cs with
  | nil => cases cs <;> simp [linearPart]
  | cons f fs ih =>
    cases cs with
    | nil => simp [linearPart]
    | cons c cs =>
      simp [linearPart, coeff_eq_zero_of_natDegree_lt (h f (by simp)),
        ih cs (fun g hg => h g (by simp [hg]))]

theorem peel_of_linearPart (fs : List ℝ[X]) (cs : List ℝ) (h : Echelon fs)
    (hl : cs.length = fs.length) :
    peel fs (linearPart fs cs) = (cs, 0) := by
  induction fs generalizing cs with
  | nil =>
    obtain rfl : cs = [] := List.length_eq_zero_iff.mp hl
    simp [peel, linearPart]
  | cons f fs ih =>
    rcases h with ⟨monic, high, tail⟩
    cases cs with
    | nil => simp at hl
    | cons a cs =>
      have hc : (a • f + linearPart fs cs).coeff f.natDegree = a := by
        simp [linearPart_high fs cs _ high, coeff_natDegree, monic.leadingCoeff, smul_eq_mul]
      simp only [linearPart, peel, hc, add_sub_cancel_left]
      rw [ih cs tail (by simpa using hl)]

theorem peel_length (fs : List ℝ[X]) (p : ℝ[X]) : (peel fs p).1.length = fs.length := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih => simp [peel,ih]

/-- Exact membership via a zero remainder, with unique recovered weights. -/
theorem peel_zero_iff (fs : List ℝ[X]) (p : ℝ[X]) (h : Echelon fs) :
    (peel fs p).2 = 0 ↔ ∃ w : List ℝ, w.length = fs.length ∧ p = linearPart fs w := by
  constructor
  · intro hr
    exact ⟨_,peel_length fs p,by simpa [hr] using peel_identity fs p⟩
  · rintro ⟨w,hw,rfl⟩
    rw [peel_of_linearPart fs w h hw]

/-- These are the actual fourteen pivots of W + D·(W + C·W), in descending
order. Distinct pivot degrees are 28,24,22,21,20,16,14,13,12,8,4,2,1,0. -/
def bBasis (c d : ℝ[X]) : List ℝ[X] :=
  [d*(c*c), d*(c*X^4), d*(c*X^2), d*(c*X), d*c, d*X^4, d*X^2, d*X, d,
    c, X^4, X^2, Polynomial.X, 1]

theorem bBasis_echelon (c d : ℝ[X]) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree = 8) (dd : d.natDegree = 12) : Echelon (bBasis c d) := by
  have dx : (Polynomial.X : ℝ[X]).Monic := monic_X
  norm_num [bBasis,Echelon,List.forall_mem_cons, Monic.mul, hc,hd,dx,
    Monic.pow, natDegree_mul, natDegree_pow,hc.ne_zero,hd.ne_zero,dc,dd,and_imp,
    forall_and, or_imp, forall_eq_or_imp]

theorem bModel_iff (p c d : ℝ[X]) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree = 8) (dd : d.natDegree = 12) :
    (peel (bBasis c d) (p-c*d^2)).2 = 0 ↔
      ∃ w : List ℝ, w.length = 14 ∧ p = c*d^2 + linearPart (bBasis c d) w := by
  rw [peel_zero_iff _ _ (bBasis_echelon c d hc hd dc dd)]
  constructor <;> rintro ⟨w,hw,e⟩ <;> refine ⟨w,hw,?_⟩ <;> linear_combination e

/-- The last two products realize the B output whenever C,D and all readout
terms are available in their indicated prefix spaces. -/
theorem two_products {V : Space ℝ} {c d u v r : ℝ[X]}
    (hc : c ∈ V) (hd : d ∈ V) (hu : u ∈ V) (hv : v ∈ V) (hr : r ∈ V) :
    Computes V 2 (c*d^2 + d*(c*u+v) + r) := by
  let g₁ : ℝ[X] := c*(d+u)
  let W := V ⊔ Submodule.span ℝ {g₁}
  have first : g₁ ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  let g₂ : ℝ[X] := d*(g₁+v)
  let Z := W ⊔ Submodule.span ℝ {g₂}
  have second : g₂ ∈ Z := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have out : g₂ + r ∈ Z :=
    Z.add_mem second (Submodule.mem_sup_left (Submodule.mem_sup_left hr))
  have eq : c*d^2 + d*(c*u+v) + r = g₂ + r := by dsimp [g₁,g₂]; ring
  rw [eq]
  exact .gate hc (V.add_mem hd hu) (.gate (Submodule.mem_sup_left hd)
    (W.add_mem first (Submodule.mem_sup_left hv)) (.finish out))

/-- Exact inverse of rows 18, 17 and 15 on the nonzero a, lambda stratum.
The three row values are the shift from the zero choices of b, e2 and e1. -/
theorem affine_rows_iff (a t6 t5 t3 d10 d9 c6 c5 b e2 e1 r18 r17 r15 : ℝ)
    (ha : a ≠ 0) (hl : t3+(d10-2*c6)*t5+(d9-2*c5)*t6 ≠ 0) :
    (r18 = t6*b+a*e2 ∧ r17 = t5*b+a*e1 ∧
      r15 = (t3+d10*t5+d9*t6)*b + 2*a*(c5*e2+c6*e1)) ↔
    (b = (r15-2*c5*r18-2*c6*r17)/(t3+(d10-2*c6)*t5+(d9-2*c5)*t6) ∧
      e2 = (r18-t6*b)/a ∧ e1 = (r17-t5*b)/a) := by
  rw [eq_div_iff hl, eq_div_iff ha, eq_div_iff ha]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨by ring,by ring,by ring⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith only [h₂],by linarith only [h₃],
      by linear_combination -h₁ - 2*c5*h₂ - 2*c6*h₃⟩

theorem constant_recovery (a delta h r11 : ℝ) (ha : a ≠ 0) (hd : delta ≠ 0) :
    r11 = a*delta*h ↔ h = r11/(a*delta) := by
  rw [eq_div_iff (mul_ne_zero ha hd),mul_comm]; exact eq_comm

theorem c1_recovery (t6 c1 r19 : ℝ) (ht : t6 ≠ 0) :
    r19 = t6*c1 ↔ c1 = r19/t6 := by
  rw [eq_div_iff ht,mul_comm]; exact eq_comm

/-- A centered monic octic modulo span(1,X,X²,X⁴). -/
def oct (u v w : ℝ) : ℝ[X] := X^8 + C u*X^6 + C v*X^5 + C w*X^3

def low (b₀ b₁ b₂ b₄ : ℝ) : ℝ[X] := C b₀+C b₁*X+C b₂*X^2+C b₄*X^4

/-- A monic degree-twelve polynomial satisfying the degree-seven prefix
identity, written in the coordinates of the guarded inverse. -/
def twelve (u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) : ℝ[X] :=
  X^12 + C (u+s)*X^10 + C (v+t)*X^9 + C d₈*X^8 + C (w+u*t+v*s)*X^7 +
  C d₆*X^6 + C d₅*X^5 + C d₃*X^3 + low d₀ d₁ d₂ d₄

theorem prefix_expansion (u v w s t A B E L b₀ b₁ b₂ b₄ : ℝ) :
    (oct u v w + C A*X^4+C B*X^2+C E*X)*(X^4+C s*X^2+C t*X) +
      C L*oct u v w + low b₀ b₁ b₂ b₄ =
    twelve u v w s t (A+u*s+L) (v*t+A*s+B+L*u) (w*s+A*t+E+L*v)
      (w*t+B*s+b₄) (B*t+E*s+L*w) (E*t+b₂) b₁ b₀ := by
  simp only [oct,low,twelve,map_add,map_mul]; ring

def prefixDelta (u v w s t : ℝ) : ℝ := w - u*t - v*s + 2*s*t

theorem prefixDelta_eq (u v w s t : ℝ) :
    prefixDelta u v w s t = w + 2*(u+s)*(v+t)-3*u*(v+t)-3*v*(u+s)+4*u*v := by
  unfold prefixDelta; ring

/-- Explicit real 4×8 product for every admissible prefix on Δ ≠ 0. -/
theorem prefix_section (u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ)
    (hΔ : prefixDelta u v w s t ≠ 0) :
    ∃ A B E L b₀ b₁ b₂ b₄ : ℝ,
      twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ =
      (oct u v w + C A*X^4+C B*X^2+C E*X)*(X^4+C s*X^2+C t*X) +
        C L*oct u v w + low b₀ b₁ b₂ b₄ := by
  let A := ((d₆-d₈*u)*t+(d₅-d₈*v)*s-v*t^2+u^2*s*t-w*s^2+u*v*s^2-u*s*w-
            (d₃-d₈*w))/prefixDelta u v w s t
  let L := d₈-A-u*s
  let B := d₆-v*t-A*s-L*u
  let E := d₅-w*s-A*t-L*v
  have he : A*(prefixDelta u v w s t) =
      (d₆-d₈*u)*t+(d₅-d₈*v)*s-v*t^2+u^2*s*t-w*s^2+u*v*s^2-u*s*w-(d₃-d₈*w) :=
    (eq_div_iff hΔ).mp rfl
  refine ⟨A,B,E,L,d₀,d₁,d₂-E*t,d₄-w*t-B*s,?_⟩
  rw [prefix_expansion]
  congr 1 <;> dsimp only [B,E,L] <;> try (solve | ring)
  unfold prefixDelta at he
  linear_combination he

/-- A gate exposes its product and preserves the existing registers. -/
private theorem gateThen {V : Space ℝ} {a b p : ℝ[X]} {n : ℕ}
    (ha : a ∈ V) (hb : b ∈ V)
    (next : ∀ W : Space ℝ, V ≤ W → a*b ∈ W → Computes W n p) : Computes V (n+1) p :=
  .gate ha hb (next _ le_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))

theorem scaled {V : Space ℝ} (k : ℝ) {p : ℝ[X]} (hp : p ∈ V) : C k*p ∈ V := by
  simpa only [← smul_eq_C_mul] using V.smul_mem k hp

theorem scalarMem {V : Space ℝ} (k : ℝ) (h : (1 : ℝ[X]) ∈ V) : C k ∈ V := by
  simpa using scaled k h

theorem lowMem {V : Space ℝ} (h₀ : (1 : ℝ[X]) ∈ V) (h₁ : X ∈ V)
    (h₂ : X^2 ∈ V) (h₄ : X^4 ∈ V) (b₀ b₁ b₂ b₄ : ℝ) : low b₀ b₁ b₂ b₄ ∈ V :=
  V.add_mem (V.add_mem (V.add_mem (scalarMem _ h₀) (scaled _ h₁)) (scaled _ h₂)) (scaled _ h₄)

theorem octic_gate (u v w : ℝ) :
    ∃ a b e d m n : ℝ, (X^4+C a*X+C b*X^2)*(X^4+C e*X+C d*X^2) =
      oct u v w + C m*X^4+C n*X^2 := by
  obtain ⟨a,b,e,d,m,n,h⟩ := Classify32.octic_section 0 u v w
  refine ⟨a,b,e,d,m,n,?_⟩
  simpa [HighStrip.H,HighStrip.G,oct,← pow_mul] using h

/-- Exact four-gate construction from 1 and X, continuing with any real
readout on the resulting registers. -/
theorem withPrefix (u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ)
    (hΔ : prefixDelta u v w s t ≠ 0) {p : ℝ[X]} {n : ℕ}
    (next : ∀ V : Space ℝ, (1 : ℝ[X]) ∈ V → X ∈ V → X^2 ∈ V → X^4 ∈ V →
      oct u v w ∈ V → twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ ∈ V → Computes V n p) :
    Computes (inputs ℝ) (n+4) p := by
  obtain ⟨A,B,E,L,b₀,b₁,b₂,b₄,eq⟩ := prefix_section _ _ _ _ _ _ _ _ _ _ _ _ _ hΔ
  obtain ⟨a,b,e,d,m,k,octeq⟩ := octic_gate u v w
  have h₀ : (1:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have h₁ : (X:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply gateThen h₁ h₁
  intro V l h₂
  rw [← sq] at h₂
  apply gateThen h₂ h₂
  intro W j h₄
  rw [← sq,← pow_mul] at h₄
  have hx := j (l h₁)
  have hx₂ := j h₂
  apply gateThen (W.add_mem (W.add_mem h₄ (scaled a hx)) (scaled b hx₂))
    (W.add_mem (W.add_mem h₄ (scaled e hx)) (scaled d hx₂))
  intro S mS ho
  rw [octeq] at ho
  have ho' : oct u v w ∈ S := by
    convert S.sub_mem (S.sub_mem ho (scaled k (mS hx₂))) (scaled m (mS h₄)) using 1; abel
  apply gateThen (S.add_mem (S.add_mem (S.add_mem ho' (scaled A (mS h₄)))
    (scaled B (mS hx₂))) (scaled E (mS hx))) (S.add_mem (S.add_mem (mS h₄)
    (scaled s (mS hx₂))) (scaled t (mS hx)))
  intro Z mz prod
  have H₀ := mz (mS (j (l h₀)))
  have H₁ := mz (mS hx)
  have H₂ := mz (mS hx₂)
  have H₄ := mz (mS h₄)
  apply next Z H₀ H₁ H₂ H₄ (mz ho')
  rw [eq]
  exact Z.add_mem (Z.add_mem prod (scaled L (mz ho'))) (lowMem H₀ H₁ H₂ H₄ ..)

/-- The possible linear corrections after the two final multiplications. -/
def readoutSpace (V : Space ℝ) (c d : ℝ[X]) : Space ℝ where
  carrier := {p | ∃ u ∈ V, ∃ v ∈ V, ∃ r ∈ V, p = d*(c*u+v)+r}
  zero_mem' := ⟨0,V.zero_mem,0,V.zero_mem,0,V.zero_mem,by ring⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,v,hv,r,hr,rfl⟩ ⟨U,hU,F,hF,R,hR,rfl⟩
    exact ⟨u+U,V.add_mem hu hU,v+F,V.add_mem hv hF,r+R,V.add_mem hr hR,by ring⟩
  smul_mem' := by
    rintro k _ ⟨u,hu,v,hv,r,hr,rfl⟩
    exact ⟨k • u,V.smul_mem k hu,k • v,V.smul_mem k hv,k • r,V.smul_mem k hr,by
      simp only [smul_eq_C_mul]; ring⟩

private theorem linearPart_mem_of {S : Space ℝ} (fs : List ℝ[X]) (w : List ℝ)
    (hs : ∀ f ∈ fs, f ∈ S) : linearPart fs w ∈ S := by
  induction fs generalizing w with
  | nil => cases w <;> exact S.zero_mem
  | cons f fs ih =>
    cases w with
    | nil => exact S.zero_mem
    | cons a w =>
      exact S.add_mem (S.smul_mem _ (hs f (by simp)))
        (ih w (fun g hg => hs g (by simp [hg])))

theorem bReadout {V : Space ℝ} {c d : ℝ[X]} (h₀ : (1 : ℝ[X]) ∈ V) (h₁ : X ∈ V)
    (h₂ : X^2 ∈ V) (h₄ : X^4 ∈ V) (hc : c ∈ V) (w : List ℝ) :
    linearPart (bBasis c d) w ∈ readoutSpace V c d := by
  have A (f : ℝ[X]) (hf : f ∈ V) : d*(c*f) ∈ readoutSpace V c d :=
    ⟨f,hf,0,V.zero_mem,0,V.zero_mem,by ring⟩
  have B (f : ℝ[X]) (hf : f ∈ V) : d*f ∈ readoutSpace V c d :=
    ⟨0,V.zero_mem,f,hf,0,V.zero_mem,by ring⟩
  have R (f : ℝ[X]) (hf : f ∈ V) : f ∈ readoutSpace V c d :=
    ⟨0,V.zero_mem,0,V.zero_mem,f,hf,by ring⟩
  have D : d ∈ readoutSpace V c d := by simpa using B 1 h₀
  apply linearPart_mem_of
  simp only [bBasis,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨A _ hc,A _ h₄,A _ h₂,A _ h₁,B _ hc,B _ h₄,B _ h₂,B _ h₁,D,
    R _ hc,R _ h₄,R _ h₂,R _ h₁,R _ h₀⟩

/-- With a vanishing fourteen-pivot remainder, the guarded prefix and two
final products give a real program from the original inputs. No assumptions
on the supplied low octic coordinates or on the final readout are needed. -/
theorem computes_of_peel_zero (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ)
    (hΔ : prefixDelta u v w s t ≠ 0) (p : ℝ[X])
    (c d : ℝ[X]) (hc : c = oct u v w + low b₀ b₁ b₂ b₄)
    (hd : d = twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀)
    (hr : (peel (bBasis c d) (p-c*d^2)).2 = 0) : Computes (inputs ℝ) 6 p := by
  apply withPrefix u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ hΔ (n:=2)
  intro V h₀ h₁ h₂ h₄ ho ht
  have hC : c ∈ V := hc ▸ V.add_mem ho (lowMem h₀ h₁ h₂ h₄ ..)
  have id := peel_identity (bBasis c d) (p-c*d^2)
  rw [hr,add_zero] at id
  obtain ⟨U,hU,F,hF,R,hR,hread⟩ := bReadout h₀ h₁ h₂ h₄ hC (d:=d)
    (peel (bBasis c d) (p-c*d^2)).1
  rw [hread] at id
  have e : p=c*d^2+d*(c*U+F)+R := by linear_combination id
  rw [e]
  exact two_products hC (hd ▸ ht) hU hF hR

def W5 (c : ℝ[X]) := spanList [c,X^4,X^2,Polynomial.X]

theorem inW5 (c : ℝ[X]) : (1:ℝ[X]) ∈ W5 c ∧ X ∈ W5 c ∧
    X^2 ∈ W5 c ∧ X^4 ∈ W5 c ∧ c ∈ W5 c := by
  refine ⟨one_mem _,tail_le _ _ (tail_le _ _ (tail_le _ _ (head_mem _ _))),
    tail_le _ _ (tail_le _ _ (head_mem _ _)),tail_le _ _ (head_mem _ _),head_mem _ _⟩

theorem repr5 {c p : ℝ[X]} (hp : p ∈ W5 c) :
    ∃ a b e f g : ℝ, p = low a b e f + C g*c := by
  obtain ⟨a,cs,hl,h⟩ := repr_linear hp
  change cs.length = 4 at hl
  rcases cs with _ | ⟨g,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨f,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨e,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨b,cs⟩ <;> simp at hl
  subst cs
  refine ⟨a,b,e,f,g,?_⟩
  rw [h]
  simp only [linearPart,low,smul_eq_C_mul]; ring

theorem fourteen {p c d u v r : ℝ[X]} (hu : u ∈ W5 c) (hv : v ∈ W5 c)
    (hr : r ∈ W5 c) (hp : p = c*d^2+d*(c*u+v)+r) :
    ∃ z : List ℝ, z.length = 14 ∧ p = c*d^2 + linearPart (bBasis c d) z := by
  obtain ⟨u₀,u₁,u₂,u₄,uc,rfl⟩ := repr5 hu
  obtain ⟨v₀,v₁,v₂,v₄,vc,rfl⟩ := repr5 hv
  obtain ⟨r₀,r₁,r₂,r₄,rc,rfl⟩ := repr5 hr
  refine ⟨[uc,u₄,u₂,u₁,u₀+vc,v₄,v₂,v₁,v₀,rc,r₄,r₂,r₁,r₀],rfl,?_⟩
  rw [hp]
  simp only [bBasis,linearPart,low,smul_eq_C_mul,map_add]; ring

def q4 (z : Fin 35 → ℝ) : ℝ[X] :=
  (X*X+C (z 0)*X)*(X*X+C (z 1)*X)

def q8 (z : Fin 35 → ℝ) : ℝ[X] :=
  (q4 z+C (z 2)*X+C (z 3)*(X*X))*(q4 z+C (z 4)*X+C (z 5)*(X*X))

def q12 (z : Fin 35 → ℝ) : ℝ[X] :=
  (q4 z+C (z 6)*X+C (z 7)*(X*X))*(q8 z+C (z 8)*X+C (z 9)*(X*X)+C (z 10)*q4 z)

def wireC (z : Fin 35 → ℝ) : ℝ[X] :=
  q8 z + C (z 11)*X + C (z 12)*(X*X) + C (z 13)*q4 z + C (z 26)

def wireD (z : Fin 35 → ℝ) : ℝ[X] :=
  q12 z + C (z 18)*X + C (z 19)*(X*X) + C (z 20)*q4 z + C (z 21)*q8 z + C (z 33)

private theorem regroup (h d u f v r a k j : ℝ[X]) :
    r + a*d + j*((h-k)*(d+u)) +
      (d+f)*((h-k)*(d+u)+v+k*d) =
    h*(d+f+j)^2+(d+f+j)*(h*(u-f-j)+(v-k*(f+j)-k*(u-f-j)+(a-j*k))) +
      (r-j*v-(a-j*k)*(f+j)) := by ring

local macro "bmem" : tactic => `(tactic| repeat' first | assumption | apply scaled | apply scalarMem | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.neg_mem)

/-- For centered normalized weights, the actual product20 wire admits the
fourteen-pivot representation, with explicitly identified C and D. -/
theorem product20_fourteen (z : Fin 35 → ℝ) (hm : z 34 = 1) (hz : z 0 + z 1 = 0) :
    ∃ w : List ℝ, w.length = 14 ∧
      Rank32.wire .product20 (fun i => C (z i)) X =
        wireC z*(wireD z)^2 + linearPart (bBasis (wireC z) (wireD z)) w := by
  let c := wireC z
  let d := q12 z
  let b := q4 z
  let g := q8 z
  let k := C (z 26)
  let j := C (z 33)
  let a := C (z 32)
  let u := C (z 14)*X+C (z 15)*(X*X)+C (z 16)*b+C (z 17)*g
  let f := C (z 18)*X+C (z 19)*(X*X)+C (z 20)*b+C (z 21)*g
  let v := C (z 22)*X+C (z 23)*(X*X)+C (z 24)*b+C (z 25)*g
  let r := C (z 27)+C (z 28)*X+C (z 29)*(X*X)+C (z 30)*b+C (z 31)*g
  have bc : b = X^4+C (z 0*z 1)*X^2 := by
    dsimp only [b,q4]; rw [map_mul]
    have e : C (z 0)+C (z 1) = (0:ℝ[X]) := by rw [← map_add,hz,map_zero]
    linear_combination X^3*e
  obtain ⟨h₀,h₁,h₂,h₄,hc⟩ := inW5 c
  have hb : b ∈ W5 c := bc ▸ (W5 c).add_mem h₄ (scaled _ h₂)
  have h₂' : (X*X : ℝ[X]) ∈ W5 c := by simpa only [sq] using h₂
  have eg : g = c-C (z 11)*X-C (z 12)*(X*X)-C (z 13)*b-k := by
    dsimp only [c,wireC,g,b,k]; abel
  have hg : g ∈ W5 c := by rw [eg]; dsimp only [k]; bmem
  have eu : u ∈ W5 c := by dsimp only [u]; bmem
  have ef : f ∈ W5 c := by dsimp only [f]; bmem
  have ev : v ∈ W5 c := by dsimp only [v]; bmem
  have er : r ∈ W5 c := by dsimp only [r]; bmem
  have ea : a-j*k = C (z 32-z 33*z 26) := by simp [a,j,k]
  have hD : wireD z = d+f+j := by dsimp only [wireD,d,f,b,g,j]; abel
  have hraw : Rank32.wire .product20 (fun i=>C (z i)) X =
      r+a*d+j*((c-k)*(d+u))+(d+f)*((c-k)*(d+u)+v+k*d) := by
    change r+a*d+j*((g+C (z 11)*X+C (z 12)*(X*X)+C (z 13)*b)*
      (d+C (z 14)*X+C (z 15)*(X*X)+C (z 16)*b+C (z 17)*g))+
      C (z 34)*((d+C (z 18)*X+C (z 19)*(X*X)+C (z 20)*b+C (z 21)*g)*
      ((g+C (z 11)*X+C (z 12)*(X*X)+C (z 13)*b)*
      (d+C (z 14)*X+C (z 15)*(X*X)+C (z 16)*b+C (z 17)*g)+
      C (z 22)*X+C (z 23)*(X*X)+C (z 24)*b+C (z 25)*g+k*d)) = _
    have e : c-k = g+C (z 11)*X+C (z 12)*(X*X)+C (z 13)*b := by
      dsimp only [c,k,g,b,wireC]; abel
    rw [hm,map_one,one_mul,e]
    simp only [u,f,v,add_assoc]
  rw [hD,hraw,regroup]
  apply fourteen (c:=c) (d:=d+f+j) (u:=u-f-j)
    (v:=v-k*(f+j)-k*(u-f-j)+(a-j*k)) (r:=r-j*v-(a-j*k)*(f+j))
  · dsimp only [j]; bmem
  · rw [ea]; dsimp only [k,j]; bmem
  · rw [ea]; dsimp only [k,j]; bmem
  · rfl

end
end MultiplicationBudget.Degree32BLinear
