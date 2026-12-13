module

public import Lib.PadicComparison.HodgeTate.Map

/-!
# Galois twists and the weight of the Hodge–Tate map

An element `g` of `Gal(ℚ̄_p/ℚ_p)` twists a p-adic test `c` by precomposing its structure map
`O_C → R` with `g` (`New.Variety.PadicTest.twist`). The twist leaves the rings `R`, `K = R[1/p]` and
`B = W(R♭)[1/p] / (ker θ)²` unchanged. Write `μ = [ε] − 1` and `χ` for the cyclotomic character.
Suppose `g` fixes `E` and `New.Variety.restrictToPairs ξ` is the image under
`New.Variety.hodgeTateMap h` of a Hodge class defined over `E`, and that `χ(g⁻¹)` is the image in
ℚ̄_p of some `t : k`. Then the twist by `g` multiplies `New.Variety.restrictToPairs ξ` by
`χ(g⁻¹)^h`.

## Main definitions and results

* `New.Variety.thickeningOver.mulMu_twist`: the inclusion `ι : K → B` (multiplication by `μ`)
  changes by the cyclotomic character `χ(g⁻¹)` (`New.cyclotomicGp`), as `g⁻¹ μ ≡ χ(g⁻¹) μ` modulo
  `μ²`.
* `New.Variety.HodgeTatePair.galTwist`: the twist on pairs `(c, K^n)` (`New.Variety.HodgeTatePair`).
* `New.Variety.HodgeTatePair.contractionPow_galTwist`: the classes
  `New.Variety.HodgeTatePair.contractionPow` (the `h`-th power of the contraction class, then the
  projection to degree zero) are compatible with the twist.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product R.
* `New.Variety.thickeningOver.mulMu`: The additive map ι: K → B sending θ(x) to the class of μx,
  where μ = [ε] − 1.
* `New.Variety.HodgeTatePair`: A pair (S,M) of a p-adic test S and a free module M of finite rank
  over T = S[1/p]; `New.Variety.HodgeTatePair.pairAlg` sends it to B_{S,M} = B_S ×_T (T ⊕ M).
* `New.Variety.hodgeTateMap`: The map λ_h: restrict a Hodge class along B_{S,M} → T ⊕ M, apply the
  h-th power of the contraction class, and project ⋀M to degree zero.
* `New.Variety.restrictToPairs`: Restriction along B_{S,M} → T, from the cohomology of N(T) on
  p-adic tests S to that of N(B_{S,M}) on pairs. `New.Variety.PairRestrictBijective` says that it is
  bijective in all degrees.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

@[expose] public section

noncomputable section

namespace New.Variety

/-! ## Twisting p-adic tests, pairs and contraction classes -/

section GaloisTwist

open CategoryTheory Period PadicTest MulSemiringAction AddCommGrpCat TotalH

variable {p : ℕ} {k : Type} [Field k]

/-- The structure map `ℂ_p → R[1/p]` of the `g`-twist of a test `c` is `g` followed by the
structure map of `c`. -/
lemma PadicTest.genericStructureMap_twist [ThePrime p] (g : Gp p) (c : PadicTest) (z : ℂ_[p]) :
    (twist g c).genericStructureMap z = c.genericStructureMap (g • z) := by
  -- Ring maps out of the localization `ℂ_[p]` of `OC` at `p` are determined on `OC`.
  have h_eq : (twist g c).genericStructureMap =
      c.genericStructureMap.comp (toRingHom (Gp p) ℂ_[p] g) :=
    IsLocalization.ringHom_ext (.powers (p : OC)) <| RingHom.ext fun _ ↦
      (genericStructureMap_coe ..).trans (c.genericStructureMap_coe _).symm
  exact RingHom.congr_fun h_eq z

/-- The lift of the `g`-twist of a test `c` to its thickening is `g` followed by the lift for `c`:
both lifts reduce to the structure map, and the lift is unique (`PadicTest.eq_uniqueLift`). -/
lemma PadicTest.uniqueLift_comp_eq_uniqueLift_twist [ThePrime p] (g : Gp p) (c : PadicTest) :
    c.uniqueLift.comp (g.toAlgHom.restrictScalars ℤ_[p]) = (PadicTest.twist g c).uniqueLift := by
  refine (PadicTest.twist g c).eq_uniqueLift _ fun z ↦ ?_
  rw [c.genericStructureMap_twist, UniformSpace.Completion.algEquiv_smul_coe]
  exact c.thickeningProj_uniqueLift (g z)

/-- For a `p`-adic test `c` with ring `R`, let `ι = mulMu` be the additive map from `K = R[1/p]` to
`B = W(R♭)[1/p]/(ker θ)²` sending `θ(x)` to the class of `μx`, where `μ = [ε] − 1`. For `g ∈ G_p`,
the `g`-twist of `c` has the same `K` and `B`, and `ι` of `c` at `t` equals `ι` of the twist at
`χ(g⁻¹) t`. Here `χ` is the cyclotomic character, and `χ(g⁻¹)` is mapped into `K` by the structure
map `ℂ_p → K`. -/
lemma thickeningOver.mulMu_twist [EmbeddedInQpBar p k] (g : Gp p) (c : PadicTest)
    (t : c.GenericRing) :
    mulMu c t = mulMu (PadicTest.twist g c)
        (c.genericStructureMap (algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val) * t) := by
  -- The ring `c.Thickening` is the same for `c` and its twist `c'`, but the structure map is
  -- twisted by `g`. So `μ` for `c` is `g⁻¹ • μ ≡ χ(g⁻¹) μ` for `c'`, modulo `μ²`, which is zero in
  -- `c'.Thickening`.
  let c' : PadicTest := PadicTest.twist g c
  obtain ⟨x, rfl⟩ : ∃ x : c.Thickening, c.thickeningProj x = t := c.thickeningProj_surjective t
  obtain ⟨a, ha⟩ : ∃ a : Ainf, g⁻¹ • mu - (cyclotomicGp g⁻¹ : ℤ_[p]) • mu = mu ^ 2 * a :=
    Lift.mu_sq_dvd_smul_mu_sub g⁻¹
  have h_tw (a : Ainf) :
      algebraMap Ainf c.Thickening (g • a) = algebraMap Ainf c'.Thickening a :=
    congrArg (algebraMap (WittVector p c.TiltRing) c.Thickening) <|
      WittVector.ext fun _ ↦ (congrArg _ (pow_one _)).trans (tiltMap_comp ..).symm
  have h_mu : mu = g • ((cyclotomicGp g⁻¹).val • mu + mu ^ 2 * a) :=
    inv_smul_eq_iff.mp (eq_add_of_sub_eq' ha)
  have h_sq : algebraMap Ainf c'.Thickening mu ^ 2 = 0 :=
    c'.ker_thickeningProj_sq.le (Ideal.pow_mem_pow c'.thetaGeneric_mu 2)
  rw [mulMu_thickeningProj, h_mu, h_tw]
  -- Lift the scalar to the thickening and move it out of `mulMu`.
  let χ := (cyclotomicGp g⁻¹).val
  let z := algebraMap ℤ_[p] (PadicAlgCl p) χ
  let lift : c'.Thickening := c.uniqueLift z
  have h_proj : c'.thickeningProj lift = c.genericStructureMap z :=
    c.thickeningProj_uniqueLift z
  let m : c'.Thickening := mulMu c' (c'.thickeningProj x)
  have h_mu_scalar : mulMu c' (c.genericStructureMap z * c.thickeningProj x) =
      lift * m :=
    (congrArg (fun s : c'.GenericRing ↦ mulMu c' (s * c'.thickeningProj x)) h_proj.symm).trans
      (mulMu_proj_mul c' lift (c'.thickeningProj x))
  refine Eq.trans ?_ h_mu_scalar.symm
  refine Eq.trans ?_ (congrArg (fun y : c'.Thickening ↦ lift * y)
    (mulMu_thickeningProj c' x)).symm
  have h_lift : lift = algebraMap ℤ_[p] c'.Thickening χ :=
    c.uniqueLift.commutes χ
  rw [h_lift, map_add, Algebra.smul_def, map_mul, map_mul, map_pow, h_sq, zero_mul, add_zero,
    ← IsScalarTower.algebraMap_apply ℤ_[p] Ainf c'.Thickening]
  exact mul_assoc _ _ _

/-- The natural map from `New.Variety.genericCoeff` after the `g`-twist to
`New.Variety.genericCoeff`. It is the identity on each `R[1/p]`. -/
def twistGenericCoeff [ThePrime p] (g : Gp p) :
    PadicTest.twist g ⋙ genericCoeff ⟶ genericCoeff where
  app c := ofHom (AddMonoidHom.id (ULift c.GenericRing))

/-- For `g` in the Galois group of `ℚ̄_p/ℚ_p`, the endofunctor of `New.Variety.HodgeTatePair`
twisting the structure map of the underlying test by `g` and keeping all other data. -/
def HodgeTatePair.galTwist [EmbeddedInQpBar p k] (g : Gp p) : HodgeTatePair ⥤ HodgeTatePair where
  obj X := ⟨PadicTest.twist g X.test, X.rank⟩
  map f := ⟨(PadicTest.twist g).map f.1, f.2⟩

/-- The identity of the exterior algebra of K^n, K = R[1/p], as a natural map from
`New.Variety.HodgeTatePair.formCoeff` to `New.Variety.HodgeTatePair.formCoeff` composed with the
g-twist. -/
def HodgeTatePair.twistForms [EmbeddedInQpBar p k] (g : Gp p) :
    formCoeff ⟶ galTwist g ⋙ formCoeff where
  app X := ofHom (AddMonoidHom.id (ULift
    (ExteriorAlgebra X.test.GenericRing ((toHodgeTest.obj X).Index → X.test.GenericRing))))

-- Unsealed, the closing `rfl` unfolds `contraction` instead of comparing its arguments.
seal contraction in
/-- The class `contractionPow h` is compatible with the `g`-twist. Restrict it along the twist of
pairs. Compose it with the identification `twistGenericCoeff g` of the coefficients. Then pull it
back along the identification `twistForms g` of the exterior algebras. The result is the class
`contractionPow h` itself. -/
lemma HodgeTatePair.contractionPow_galTwist [EmbeddedInQpBar p k] (g : Gp p) (h : ℕ) :
    pullbackAlong (twistForms g)
        (comp (TotalH.map (restrictAlong (galTwist g)) (contractionPow h))
          (TotalH.homClass (toTest.whiskerLeft (twistGenericCoeff g)))) =
      contractionPow h := by
  induction h with
  | zero =>
    -- both sides are the class of the projection to degree zero
    rw [contractionPow, map_homClass, pullbackAlong_pullbackAlong]
    -- The exterior algebras of `Index → baseAlg` and of `Index → X.test.GenericRing` carry
    -- the same module structure only up to unfolding, so `homClass_comp` matches only up to that.
    exact (homClass_comp ..).symm
  | succ h ih =>
    -- Move `twistForms g` past the class of the cocycle `contractionCocycle`, then use the
    -- induction hypothesis. The side goal, that `twistForms g` carries the twisted cocycle to
    -- `contractionCocycle`, holds by definition.
    rw [contractionPow, map_comp_assoc, Cocycle.map_cohomClass_restrict,
      ← comp_assoc_of_sq (contractionCocycle.cohomClass_naturality ..), ih]
    exact fun _ _ _ ↦ rfl

end GaloisTwist

/-! ## Galois action in weight h -/

section GaloisWeight

open CategoryTheory Functor TotalH HodgeTatePair

variable {p : ℕ} {k E : Type} [Field k] [EmbeddedInQpBar p k] {g : Gp p} [Field E] [Algebra E k]

-- Compare the two orders of restriction and twisting via pull_trans, keeping the
-- coefficient functors abstract so we need not unfold the implementation of Ext.
private lemma toTotalH_pull_toTest_pull_twist
    {F₀ N₀ : AbFunctor PadicTest} {M₀ : AbFunctor HodgeTatePair} {n : ℕ}
    (β₀ : PadicTest.twist g ⋙ F₀ ⟶ F₀)
    (τ₀ : N₀ ⟶ PadicTest.twist g ⋙ N₀)
    (ρ₀ : M₀ ⟶ toTest ⋙ N₀)
    (T₀_hom : M₀ ⟶ galTwist g ⋙ M₀)
    (h_comm : T₀_hom ≫ (galTwist g).whiskerLeft ρ₀ = ρ₀ ≫ toTest.whiskerLeft τ₀)
    (ξ₀ : H N₀ F₀ n) :
    ((Comparison.restrict toTest F₀).pull ρ₀ n
        ((Comparison.of (PadicTest.twist g) β₀).pull τ₀ n ξ₀)).toTotalH =
      TotalH.comp (homClass T₀_hom)
        (TotalH.comp
          (TotalH.map (restrictAlong (galTwist g))
            ((Comparison.restrict toTest F₀).pull ρ₀ n ξ₀).toTotalH)
          (homClass (toTest.whiskerLeft β₀) :
            TotalH (galTwist g ⋙ (toTest ⋙ F₀)) (toTest ⋙ F₀))) := by
  let c₁ : Comparison F₀ F₀ := Comparison.of (PadicTest.twist g) β₀
  let c₂ : Comparison F₀ (toTest ⋙ F₀) := Comparison.restrict toTest F₀
  let β' : (restrictAlong (galTwist g)).obj (toTest ⋙ F₀) ⟶ toTest ⋙ F₀ := toTest.whiskerLeft β₀
  let T' : M₀ ⟶ (restrictAlong (galTwist g)).obj M₀ := T₀_hom
  let c₃ : Comparison (toTest ⋙ F₀) (toTest ⋙ F₀) := Comparison.of (galTwist g) β'
  dsimp only [Abelian.Ext.toTotalH]
  rw [map_of]
  change DirectSum.of _ n (c₂.pull ρ₀ n (c₁.pull τ₀ n ξ₀)) =
    TotalH.comp (homClass T') (TotalH.comp _ (homClass β'))
  rw [of_comp_homClass, pullbackAlong_of]
  refine congrArg (DirectSum.of _ n) ?_
  change c₂.pull ρ₀ n (c₁.pull τ₀ n ξ₀) = c₃.pull T₀_hom n (c₂.pull ρ₀ n ξ₀)
  rw [Comparison.pull_trans (c := c₁) (c' := c₂), Comparison.pull_trans (c := c₂) (c' := c₃)]
  exact congrArg₂
    (fun (γ : (galTwist g ⋙ toTest) ⋙ F₀ ⟶ toTest ⋙ F₀)
        (η : M₀ ⟶ (galTwist g ⋙ toTest) ⋙ N₀) ↦
      Comparison.pull ⟨galTwist g ⋙ toTest, γ⟩ η n ξ₀)
    (NatTrans.ext (funext fun X ↦
      (Category.comp_id (β₀.app X.test)).trans (Category.id_comp (β₀.app X.test)).symm))
    h_comm.symm

-- On the thickening use the identity, and on the square-zero extension use S.
-- Only the two component formulas and naturality of S enter the construction.
private lemma exists_galTwist_pairHom
    (hg : ∀ z : E, g (algebraMap k (PadicAlgCl p) (algebraMap E k z)) =
      algebraMap k (PadicAlgCl p) (algebraMap E k z))
    {t : k}
    (ht : algebraMap k (PadicAlgCl p) t =
      algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val)
    (S : ((toHodgeTest ⋙ (HodgeTest.baseComparison (k := k) (E := E)).functor) ⋙
        HodgeTest.sqZeroExt) ⟶
      galTwist g ⋙
        ((toHodgeTest ⋙ (HodgeTest.baseComparison (k := k) (E := E)).functor) ⋙
          HodgeTest.sqZeroExt))
    (hS_fst : ∀ (X : HodgeTatePair)
      (x : ((toHodgeTest ⋙ (HodgeTest.baseComparison (k := k) (E := E)).functor) ⋙
        HodgeTest.sqZeroExt).obj X), (S.app X x).fst = x.fst)
    (hS_snd : ∀ (X : HodgeTatePair)
      (x : ((toHodgeTest ⋙ (HodgeTest.baseComparison (k := k) (E := E)).functor) ⋙
        HodgeTest.sqZeroExt).obj X),
      (show Fin X.rank → X.GenericRing from (S.app X x).snd) =
        t • (show Fin X.rank → X.GenericRing from x.snd)) :
    ∃ T : pairAlg ⋙ restrictAlg E k ⟶ galTwist g ⋙ pairAlg ⋙ restrictAlg E k,
      ∀ (X : HodgeTatePair) (x : (pairAlg ⋙ restrictAlg E k).obj X),
        (T.app X x).val.snd = S.app X x.val.snd := by
  let A : HodgeTatePair ⥤ CommAlg E := pairAlg ⋙ restrictAlg E k
  let T₀ (X : HodgeTatePair) : A.obj X ⟶ (galTwist g ⋙ A).obj X := CommAlg.homOfRingHom
    ((RingHom.prodMap (.id _) (S.app X).hom.toRingHom).restrict _ _
      fun x hx ↦ hx.trans (hS_fst X x.2).symm)
    fun z ↦ Subtype.ext (Prod.ext ((congrArg _ (hg z).symm).trans (DFunLike.congr_fun
      (PadicTest.uniqueLift_comp_eq_uniqueLift_twist g X.test) _)) ((S.app X).hom.commutes' z))
  have h_nat (X Y : HodgeTatePair) (f : X ⟶ Y) :
      A.map f ≫ T₀ Y = T₀ X ≫ (galTwist g ⋙ A).map f := by
    -- Scaling by t compensates for the twist of mulMu.
    have h_scal (m : Fin X.rank → X.GenericRing) :
        Y.test.genericStructureMap (algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val) *
          (show Y.test.GenericRing from (f.snd m).1) = (f.snd (t • m)).1 := by
      rw [← ht, ← algebraMap_smul X.GenericRing, map_smulₛₗ, RingHom.coe_coe, AlgHom.commutes]
      rfl
    ext z
    refine Subtype.ext (Prod.ext ?_ (ConcreteCategory.congr_hom (S.naturality f) _))
    refine congrArg (_ + ·) ((thickeningOver.mulMu_twist g Y.test _).trans ?_)
    exact congrArg (thickeningOver.mulMu (PadicTest.twist g Y.test))
      ((h_scal z.val.2.2).trans (congrArg (fun m ↦ (f.snd m).1) (hS_snd X z.val.2).symm))
  exact ⟨⟨T₀, h_nat⟩, fun _ _ ↦ rfl⟩

/-- Let `g` in `Gal(ℚ̄_p/ℚ_p)` fix the subfield `E` of `k ⊆ ℚ̄_p`. Let `x` be a Hodge class of `N`
over `E`, meaning a degree-`q` Ext class from `(A, M) ↦ N(A ⊕ M)` to `(A, M) ↦ ⋀_A M`. Let `ξ` be a
degree-`n` class on `p`-adic tests `S` (families of valuation rings over O_C) with coefficients
`S[1/p]`, such that `hodgeTateMap h x.baseChange = restrictToPairs ξ`. Here `hodgeTateMap h` uses
the `h`-th power of the contraction class, and `restrictToPairs` is the restriction from tests to
pairs of a test and a free module. Let `t : k` map to the value of the cyclotomic character at
`g⁻¹`. Let `τ` be the identity of each ring `S[1/p]`, viewed as an `E`-algebra map from the ring of
`S` to that of its twist by `g`. Then the pull-back of `ξ` along the twist by `g`, `τ` and the
identification `twistGenericCoeff g` of the coefficients has the same image under `restrictToPairs`
as `t ^ h • ξ`. -/
theorem hodgeTateMap_galois_twist
    (hg : ∀ z : E, g (algebraMap k (PadicAlgCl p) (algebraMap E k z)) =
      algebraMap k (PadicAlgCl p) (algebraMap E k z))
    {N : AbFunctor (CommAlg E)} {q h n : ℕ} {x : HodgeH N q} {t : k}
    {ξ : H (genericOver ⋙ restrictAlg E k ⋙ N) genericCoeff n}
    (hξ : hodgeTateMap h x.baseChange = restrictToPairs ξ)
    (ht : algebraMap k (PadicAlgCl p) t = algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val) :
    let τ : genericOver ⋙ restrictAlg E k ⟶ PadicTest.twist g ⋙ genericOver ⋙ restrictAlg E k :=
      .mk fun (c : PadicTest) ↦
      CommAlg.homOfRingHom (.id c.GenericRing) fun (z : E) ↦
        ((c.genericStructureMap_twist g _).trans (congrArg c.genericStructureMap
          ((UniformSpace.Completion.algEquiv_smul_coe ..).trans (congrArg _ (hg z))))).symm
    restrictToPairs
        ((Comparison.of (PadicTest.twist g) (twistGenericCoeff g)).pull (whiskerRight τ N) n ξ :
        H (genericOver ⋙ restrictAlg E k ⋙ N) genericCoeff n) =
      restrictToPairs (t ^ h • ξ) := by
  -- The twist by `g`, combined with scaling the module of a pair by `t`, gives a map `T` over `E`
  -- from `pairAlg` to its twist. The claim is then a computation of Yoneda products: twisting moves
  -- past `contractionPow h` (`contractionPow_galTwist`) and turns into the scaling
  -- `HodgeTest.scaleModule t` (`pull_twist`).
  intro τ
  let φ : HodgeTest k ⥤ HodgeTest E := (HodgeTest.baseComparison (k := k) (E := E)).functor
  let σ : toHodgeTest ⋙ φ ⟶ galTwist g ⋙ toHodgeTest ⋙ φ :=
    toHodgeTest.whiskerLeft (HodgeTest.scaleModule t φ) ≫ .mk fun X ↦ ⟨τ X.test, .id⟩
  let B : HodgeTatePair ⥤ CommAlg E := (toHodgeTest ⋙ φ) ⋙ HodgeTest.sqZeroExt
  let S : B ⟶ galTwist g ⋙ B := whiskerRight σ HodgeTest.sqZeroExt
  obtain ⟨T, hT⟩ := exists_galTwist_pairHom hg ht S (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let A : HodgeTatePair ⥤ CommAlg E := pairAlg ⋙ restrictAlg E k
  let y : H (A ⋙ N) (toHodgeTest ⋙ hodgeCoeff) q :=
    (Comparison.restrict toHodgeTest _).pull (whiskerRight toSqZero (restrictAlg E k ⋙ N)) q
      x.baseChange
  let α : TotalH (A ⋙ N) (galTwist g ⋙ A ⋙ N) := homClass (whiskerRight T N)
  let β : TotalH (galTwist g ⋙ scalarCoeff) scalarCoeff :=
    homClass (toTest.whiskerLeft (twistGenericCoeff g))
  let u : TotalH (galTwist g ⋙ formCoeff) scalarCoeff :=
    TotalH.comp (TotalH.map (restrictAlong (galTwist g)) (contractionPow h)) β
  let s : formCoeff ⟶ formCoeff := toHodgeTest.whiskerLeft (HodgeTest.scaleModule t hodgeCoeff)
  have h_tw : pullbackAlong (twistForms g) u = contractionPow h := contractionPow_galTwist g h
  -- The class `y` comes from the Hodge class `x` over `E`, so its twist along `T` is its scaling
  -- by `t`.
  have h_pull : TotalH.comp α (TotalH.map (restrictAlong (galTwist g)) y.toTotalH) =
      TotalH.comp y.toTotalH (homClass (s ≫ twistForms g)) := by
    refine pull_twist (Comparison.pull_trans _) σ (whiskerRight T N) (by ext; rfl) ?_
    ext : 2
    -- `using!`: the goal carries identity whiskerings `toHodgeTest.whiskerLeft (𝟙 _)` that `simp`
    -- does not remove; they unfold to `𝟙`
    simpa using! (N.map_commSq ⟨by ext; apply hT⟩).w
  have h_step1 : restrictToPairs
      ((Comparison.of (PadicTest.twist g) (twistGenericCoeff g)).pull (whiskerRight τ N) n ξ :
        H (genericOver ⋙ restrictAlg E k ⋙ N) genericCoeff n) =
      TotalH.comp α
        (TotalH.comp (TotalH.map (restrictAlong (galTwist g)) (restrictToPairs ξ)) β) :=
    toTotalH_pull_toTest_pull_twist (twistGenericCoeff g) (whiskerRight τ N)
      (whiskerRight toGeneric (restrictAlg E k ⋙ N)) (whiskerRight T N)
      (NatTrans.ext (funext fun _ ↦
        (N.map_commSq ⟨by ext; apply congrArg TrivSqZeroExt.fst (hT ..)⟩).w)) ξ
  -- Here `restrictToPairs ξ = TotalH.comp y.toTotalH (contractionPow h)` by `hξ`.
  calc
    _ = TotalH.comp α
        (TotalH.comp (TotalH.map (restrictAlong (galTwist g)) (restrictToPairs ξ)) β) := h_step1
    _ = TotalH.comp α (TotalH.comp (TotalH.map (restrictAlong (galTwist g)) y.toTotalH) u) := by
      rw [← hξ]
      exact congrArg _ (TotalH.map_comp_assoc ..)
    _ = TotalH.comp y.toTotalH (pullbackAlong (s ≫ twistForms g) u) := comp_assoc_of_sq h_pull _
    _ = TotalH.comp y.toTotalH (pullbackAlong s (contractionPow h)) := by
      rw [← pullbackAlong_pullbackAlong, h_tw]
    _ = restrictToPairs (t ^ h • ξ) := by
      -- scaling the module by `t` multiplies `contractionPow h` by `t ^ h`
      rw [restrictToPairs.map_smul, ← hξ, scaleModule_comp_contractionPow, comp_smul]
      rfl

end GaloisWeight

end New.Variety

end
