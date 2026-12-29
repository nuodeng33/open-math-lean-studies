import MirrorEigen

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

abbrev Table (ι K : Type) := (ι → ι) → K
def polarity (K : Type) [Field K] (s : Signed ι) : K :=
  (Int.castRingHom K) (↑(∏ i, s.face i) : ℤ)

omit [CharZero K] [DecidableEq ι] in
theorem pol_mul (s t : Signed ι) :
    polarity K (s*t) = polarity K s * polarity K t := by
  unfold polarity
  change (Int.castRingHom K) (↑(∏ i, s.face (t.perm i) * t.face i) : ℤ) = _
  rw [Finset.prod_mul_distrib,Equiv.prod_comp t.perm s.face,Units.val_mul,map_mul]

def tableAct (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] :
    Signed ι →* Module.End K (Table ι K) where
  toFun s :=
    { toFun := fun v a => polarity K s * v (a ∘ s.perm)
      map_add' := by
        intro u v
        funext a
        exact mul_add _ _ _
      map_smul' := by
        intro c v
        funext a
        change polarity K s * (c * v (a ∘ s.perm)) = c * (polarity K s * v (a ∘ s.perm))
        rw [mul_left_comm] }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext a
    change (Int.castRingHom K) (↑(∏ _ : ι, (1:ℤˣ)) : ℤ) * v a = v a
    simp
  map_mul' s t := by
    apply LinearMap.ext
    intro v
    funext a
    change polarity K (s*t) * v (a ∘ s.perm ∘ t.perm) =
      polarity K s * (polarity K t * v (a ∘ s.perm ∘ t.perm))
    rw [pol_mul,mul_assoc]

def bare (p : Equiv.Perm ι) : Signed ι := ⟨p, fun _ => 1⟩

def sgn (K : Type) [Field K] (p : Equiv.Perm ι) : K :=
  (Int.castRingHom K) (↑(Equiv.Perm.sign p) : ℤ)

omit [CharZero K] in
theorem sgn_mul (p q : Equiv.Perm ι) :
    sgn K (p*q) = sgn K p * sgn K q := by
  unfold sgn
  rw [map_mul,Units.val_mul,map_mul]

omit [CharZero K] in
theorem sgn_polarity (s : Signed ι) :
    signedChar K ι s = sgn K s.perm * polarity K s := by
  change (Int.castRingHom K) (↑(Equiv.Perm.sign s.perm * ∏ i, s.face i) : ℤ) = _
  rw [Units.val_mul,map_mul]
  rfl

omit [CharZero K] in
theorem tableCondition (v : Table ι K) :
    (∀ s, tableAct K ι s v = signedChar K ι s • v) ↔
    ∀ (p : Equiv.Perm ι) (a : ι → ι), v (a ∘ p) = sgn K p * v a := by
  constructor
  · intro h p a
    have e := congrFun (h (bare p)) a
    change polarity K (bare p) * v (a ∘ p) = signedChar K ι (bare p) * v a at e
    have he : polarity K (bare p) = 1 := by simp [polarity,bare]
    simpa only [sgn_polarity,he,mul_one,one_mul,show (bare p).perm = p from rfl] using e
  · intro h s
    funext a
    change polarity K s * v (a ∘ s.perm) = signedChar K ι s * v a
    rw [h,sgn_polarity,mul_left_comm,mul_assoc]


end ProjectSign
