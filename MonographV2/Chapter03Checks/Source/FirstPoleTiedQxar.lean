import FirstPoleTiedTests
import FirstPoleTiedPoleRel
import FirstPoleTiedFix

/-! A denominator-free elimination for the corner with x=a=r=1.
In rows 0, 2 and 3 the relevant parts are
  P₀ = 54 (b L + f g),  P₂ = A + 81 g u,
  P₃ = B + 243 g u + 81 b u M.
Consequently −3u M P₀ + (2f M − 6L) P₂ + 2L P₃ contains no u.
The integer identity is checked on the actual chart coefficients before
passing to the residue field. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 16000000
open IsLocalRing Sparse

namespace Qxar
def fixed : Fix := ⟨[],[0,5,10]⟩
def selected (j : Fin 11) : IP := fixed.result ((terms j).map packed)

/- P₂ = A₂ + u C₂ and P₃ = A₃ + u C₃.  The cancellation only
requires the small identity Q₀P₀ + Q₂C₂ + Q₃C₃ = 0. -/
def Q0 : IP :=
  [(0,180), (4096,360), (262144,-9), (73786976294838206592,60), (4722366482869645213696,-300)]
def P0 : IP :=
  [(64,-1620), (4160,-9720), (8256,-9720), (17039360,54), (73786976294838206656,-1620),
   (73786976294838210752,-3240), (4722366482869645213760,8100), (4722366482869645217856,16200),
   (4796153459164483420352,14580), (9444732965739290427456,972)]
def Q2 : IP :=
  [(0,180), (4096,1080), (8192,1080), (262144,-120), (266240,-240), (524288,6), (73786976294838206592,180),
   (73786976294838210688,360), (73786976294838468736,-40), (4722366482869645213696,-900),
   (4722366482869645217792,-1800), (4722366482869645475840,200), (4796153459164483420288,-1620),
   (9444732965739290427392,-108)]
def Q3 : IP :=
  [(0,-60), (4096,-360), (8192,-360), (73786976294838206592,-60), (73786976294838210688,-120),
   (4722366482869645213696,300), (4722366482869645217792,600), (4796153459164483420288,540),
   (9444732965739290427392,36)]
def A2 : IP :=
  [(0,-81), (64,-648), (4160,-3240), (8256,-4860), (12352,-3240), (16777216,135), (16781312,405),
   (16785408,162), (4722366482869645213760,12960), (4722366482869645217856,63180), (4722366482869645221952,63180),
   (4722366482869645475904,-3240), (4722366482869645480000,-6480), (4722366482869645738048,135),
   (4722366482869661990912,-1215), (4722366482869661995008,-486), (4796153459164483420352,21060),
   (4796153459164483424448,42120), (4796153459164483682496,-1080), (4796153459164500197504,-810),
   (4869940435459321626944,1782), (9444732965739290427456,-29970), (9444732965739290431552,-59940),
   (9444732965739290689600,5400), (9444732965739307204608,-108), (9518519942034128634048,-76680),
   (14167099448608935641152,-5778)]
def C2 : IP :=
  [(16777216,81)]
def A3 : IP :=
  [(0,405), (64,3240), (4160,16200), (8256,38880), (12352,48600), (262208,-675), (266304,-2025),
   (270400,-2754), (16777216,-675), (16781312,-2025), (16785408,-2754), (17039360,108),
   (17043456,162), (18014398509482048,405), (73786976294838206656,8100), (73786976294838210752,24300),
   (73786976294838214848,30780), (73786976294854983808,-1620), (73786976294854987904,-3240),
   (73786976294871760960,81), (4722366482869645213760,10800), (4722366482869645217856,-84240),
   (4722366482869645221952,-233280), (4722366482869645475904,10935), (4722366482869645480000,27702),
   (4722366482869645738048,-756), (4722366482869661990912,-945), (4722366482869661995008,3942),
   (4722366482869662253056,-324), (4796153459164483420352,-125550), (4796153459164483424448,-304560),
   (4796153459164483682496,9450), (4796153459164500197504,12150), (4869940435459321626944,-30132),
   (9444732965739290427456,-48600), (9444732965739290431552,96228), (9444732965739290689600,-9504),
   (9518519942034128634048,209250), (14167099448608935641152,8640)]
def C3 : IP :=
  [(64,-4860), (4160,-9720), (262208,243), (16777216,243), (73786976294838206656,-1620),
   (4722366482869645213760,8100)]
def center : Fix := ⟨[1,2,3,4,6,8,9,11,12],[]⟩
def uKey : ℕ := 64^7

theorem row0 : selected 0=P0 := by decide +kernel
theorem row2 : selected 2=plus A2 (shift uKey 1 C2) := by decide +kernel
theorem row3 : selected 3=plus A3 (shift uKey 1 C3) := by decide +kernel
theorem cancel : check [(Q0,P0),(Q2,C2),(Q3,C3)]=true := by decide +kernel

def elim {F : Type} [CommRing F] (v : ℕ → F) : F :=
  Sparse.read v Q2*Sparse.read v A2 + Sparse.read v Q3*Sparse.read v A3

theorem map_elim {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (v : ℕ → F) :
    φ (elim v) = elim (φ ∘ v) := by
  rw [elim,elim,map_add,map_mul,map_mul,read_map,read_map,read_map,read_map]

variable {K : Type} [Field K]

theorem row (R S : K) (z : Fin 11 → K) (a : z 0=1) (x : z 5=1) (r : z 10=1)
    (j : Fin 11) : Sparse.read (vec R S z) (selected j) = liftRow R S z j := by
  have hd : fixed.valid (vec R S z) := by
    constructor
    · simp [fixed]
    intro i hi
    simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact a
    · exact x
    · exact r
  rw [selected,Fix.result_value hd,liftRow]
  have inside : ∀ t ∈ terms j, t ∈ terms j := fun _ h => h
  generalize eq : terms j=l
  have sub : ∀ t ∈ l,t ∈ terms j := by rw [← eq]; exact inside
  clear eq inside
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,packed,Sparse.read,
      representation R S z j t (sub t List.mem_cons_self)]
    exact congrArg (liftTerm R S z t + ·) (ih (fun t h => sub t (List.mem_cons_of_mem _ h)))

theorem eliminate (t p q a b h k : K)
    (e : a+t*p=0) (f : b+t*q=0) (g : h*p+k*q=0) : h*a+k*b=0 := by
  rw [eq_neg_of_add_eq_zero_left e,eq_neg_of_add_eq_zero_left f]
  calc
    _ = -t*(h*p+k*q) := by ring
    _ = 0 := by rw [g,mul_zero]

theorem relation (R S : K) (z : Fin 11 → K) (a : z 0=1) (x : z 5=1) (r : z 10=1)
    (h : ∀ j,liftRow R S z j=0) : elim (vec R S z)=0 := by
  have h0 := (row R S z a x r 0).trans (h 0)
  have h2 := (row R S z a x r 2).trans (h 2)
  have h3 := (row R S z a x r 3).trans (h 3)
  have hu : TransferBase64.mkeyExpsLe 15 31 uKey=true := by decide +kernel
  rw [row0] at h0
  rw [row2,read_plus,read_shift _ hu 1 C2 (by decide +kernel)] at h2
  rw [row3,read_plus,read_shift _ hu 1 C3 (by decide +kernel)] at h3
  have hx := check_sound (vec R S z) _ cancel
  simp only [value,h0,mul_zero,zero_add,add_zero] at hx
  exact eliminate _ _ _ _ _ _ _ h2 h3 hx

theorem same {v w : ℕ → K} (n i k : ℕ)
    (e : ∀ j < n, k / 64^j % 64 ≠ 0 → v (i+j) = w (i+j)) :
    TransferBase64.evalMKey v n i k = TransferBase64.evalMKey w n i k := by
  induction n generalizing i k with
  | zero => rfl
  | succ n ih =>
    have hd : v i^(k%64) = w i^(k%64) := by
      by_cases z : k%64=0
      · rw [z,pow_zero,pow_zero]
      have h0 : v i=w i := by simpa using e 0 (Nat.zero_lt_succ n) (by simpa using z)
      rw [h0]
    rw [TransferBase64.evalMKey,TransferBase64.evalMKey,hd]
    congr 1
    apply ih
    intro j hj nz
    rw [Nat.div_div_eq_div_mul,←pow_succ'] at nz
    rw [show i+1+j=i+(j+1) by omega]
    exact e (j+1) (Nat.succ_lt_succ hj) nz

theorem forget {v w : ℕ → K} (e : ∀ i < 15, i≠7 → v i=w i) (l : IP)
    (h : l.all (fun t => decide (t.1 / 64^7 % 64=0))=true) :
    Sparse.read v l = Sparse.read w l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨k,c⟩ := t
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Sparse.read,Sparse.read,ih h.2]
    have m : TransferBase64.evalMKey v 15 0 k = TransferBase64.evalMKey w 15 0 k := by
      apply same
      intro j hj nz
      rw [Nat.zero_add]
      exact e j hj (by intro he;subst j;exact nz h.1)
    rw [m]

theorem absent {v w : ℕ → K} (e : ∀ i < 15, i≠7 → v i=w i) :
    elim v=elim w := by
  rw [elim,elim,forget e Q2 (by decide +kernel),forget e A2 (by decide +kernel),
    forget e Q3 (by decide +kernel),forget e A3 (by decide +kernel)]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {V : Valuation K Γ}

theorem specialize (R S : K) (w : Fin 11 → K)
    (hR : V R≤1) (hS : V S≤1) (hw : ∀ i,V (w i)≤1)
    (eq : elim (vec R S w)=0) :
    elim (vec (ground V R) (ground V S) (ground V ∘ w))=0 := by
  let A := V.valuationSubring
  let t : Fin 11 → A := fun i => ⟨w i,hw i⟩
  let a : A := ⟨R,hR⟩
  let b : A := ⟨S,hS⟩
  have e : elim (vec a b t)=0 := by
    apply A.subtype_injective
    rw [map_elim,vec_map,map_zero]
    exact eq
  have l : ground V ∘ w = residue A ∘ t := funext fun i => ground_lift V (t i)
  rw [l,show ground V R=residue A a from ground_lift V a,
    show ground V S=residue A b from ground_lift V b,←vec_map,←map_elim,e,map_zero]

theorem constant {F : Type} [Field F] (v : ℕ → F) (h : center.valid v)
    (p : IP) (c : ℤ) (e : center.result p=[(0,c)]) : Sparse.read v p=(c:F) := by
  have hz : ∀ n i,TransferBase64.evalMKey v n i 0=1 := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih => intro i; simp [TransferBase64.evalMKey,ih]
  rw [Fix.prove h e,Sparse.read,hz,Sparse.read,mul_one,add_zero]

theorem specialized {F : Type} [Field F] (v : ℕ → F) (h : center.valid v) :
    elim v=((-38880:ℤ):F) := by
  rw [elim,constant v h Q2 180 (by decide +kernel),constant v h A2 (-81) (by decide +kernel),
    constant v h Q3 (-60) (by decide +kernel),constant v h A3 405 (by decide +kernel)]
  have hc : (180:ℤ)*(-81)+(-60)*405 = -38880 := by decide
  simpa only [Int.cast_mul,Int.cast_add] using congrArg (fun n : ℤ => (n:F)) hc

theorem impossible {F : Type} [Field F] [CharP F 31] (v : ℕ → F) (h : center.valid v)
    (e : elim v=0) : False := by
  rw [specialized v h] at e
  have bad := (CharP.intCast_eq_zero_iff F 31 (-38880)).mp e
  exact (by decide : ¬(31:ℤ) ∣ -38880) bad

theorem equal_vec (R S : K) (w z : Fin 11 → K)
    (e : ∀ i : Fin 11, i≠7 → w i=z i) (i : ℕ) (hi : i<15) (hne : i≠7) :
    vec R S w i=vec R S z i := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact e 0 (by decide)
  · exact e 1 (by decide)
  · exact e 2 (by decide)
  · exact e 3 (by decide)
  · exact e 4 (by decide)
  · exact e 5 (by decide)
  · exact e 6 (by decide)
  · exact e 8 (by decide)
  · exact e 9 (by decide)
  · exact e 10 (by decide)
  · exact Eq.trans (show vec R S w 11=R from rfl) (show R=vec R S z 11 from rfl)
  · exact Eq.trans (show vec R S w 12=S from rfl) (show S=vec R S z 12 from rfl)
  · exact Eq.trans (show vec R S w 13=0 from rfl) (show 0=vec R S z 13 from rfl)
  · exact Eq.trans (show vec R S w 14=0 from rfl) (show 0=vec R S z 14 from rfl)

theorem center_valid {F : Type} [Field F] (R S : F) (y : Fin 11 → F)
    (b : y 1=0) (d : y 2=0) (f : y 3=0) (g : y 4=0) (t : y 6=0)
    (c : y 8=0) (s : y 9=0) (hR : R=0) (hS : S=0) : center.valid (vec R S y) := by
  constructor
  · intro i hi
    simp only [center,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact b
    · exact d
    · exact f
    · exact g
    · exact t
    · exact c
    · exact s
    · exact hR
    · exact hS
  · simp [center]
end Qxar

theorem exclude_qxar {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K}
    [CharP (IsLocalRing.ResidueField V.valuationSubring) 31]
    (p : Chart V true true R S z) (x : z 5=1) (a : z 0=1) (r : z 10=1)
    (d : V (z 2)<1) (b : V (z 1)<1) (g : V (z 4)<1) (u : 1<V (z 7))
    (f : V (z 3)<1) (t : V (z 6)<1) (c : V (z 8)<1) (s : V (z 9)<1) : False := by
  let w : Fin 11 → K := fun i => if i=7 then (z 7)⁻¹ else z i
  have agree (i : Fin 11) (hi : i≠7) : w i=z i := ite_eq_right hi
  have hw (i : Fin 11) : V (w i)≤1 := by
    by_cases e : i=7
    · subst i
      rw [show w 7=(z 7)⁻¹ from rfl,map_inv₀]
      exact (inv_lt_one_of_one_lt₀ u).le
    rw [agree i e]
    by_cases e' : i=8
    · subst i; exact c.le
    exact p.bound i e e'
  have ho := Qxar.equal_vec R S w z agree
  have hv : Qxar.elim (vec R S w)=0 :=
    (Qxar.absent (v:=vec R S w) (w:=vec R S z) ho).trans
      (Qxar.relation R S z a x r p.eq)
  have ht := Qxar.specialize (V:=V) R S w p.r.le p.t.le hw hv
  have sm (i : Fin 11) (e : i≠7) (h : V (z i)<1) : (ground V ∘ w) i=0 := by
    rw [Function.comp_apply,agree i e]
    exact ground_small V h
  have center := Qxar.center_valid (F:=IsLocalRing.ResidueField V.valuationSubring) (ground V R) (ground V S) (ground V ∘ w)
    (sm 1 (by decide) b) (sm 2 (by decide) d) (sm 3 (by decide) f)
    (sm 4 (by decide) g) (sm 6 (by decide) t) (sm 8 (by decide) c)
    (sm 9 (by decide) s) (ground_small V p.r) (ground_small V p.t)
  exact Qxar.impossible (F:=IsLocalRing.ResidueField V.valuationSubring)
    (vec (ground V R) (ground V S) (ground V ∘ w)) center ht

#print axioms Qxar.relation
#print axioms Qxar.absent
#print axioms Qxar.specialized
#print axioms exclude_qxar
end
end MultiplicationBudget.BReflection.Balanced
