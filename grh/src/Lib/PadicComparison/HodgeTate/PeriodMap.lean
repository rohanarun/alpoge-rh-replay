module

public import Lib.GaloisRep.Main.LocalConditions
public import Lib.PadicComparison.HodgeTate.GaloisWeight
public import Lib.PadicComparison.Primitive.ComparisonTheorem
public import Lib.PadicComparison.Primitive.Periods

/-!
# The period map for ℓ-adic cohomology on p-adic tests, and Hodge–Tate weights

This file compares the geometric cohomology `New.Variety.ellAdicCohom R Ω n` of an `R`-scheme `Y`
(`Ω` an `R`-algebra on which a group `Γ` acts by ring maps fixing the image of `R`), written
`V^n(Y)`, with the cohomology of the points of `Y` in `p`-adic tests. A vector has weight `h`
(`New.HasHodgeTateWeight`) if Galois acts on it by the `(-h)`-th power of the cyclotomic character.

## Main definitions and results

* `New.Variety.toTwistAlg`: the identity of a `p`-adic test as an `R`-algebra map to its Galois
  twist.
* `New.Variety.exists_period_map`: the period map is natural, Galois equivariant, and bijective for
  proper charted `Y`. It is the pull-back along the comparison of
  `New.Variety.exists_primitive_period_comparison`.
* `New.Variety.exists_hasHodgeTateWeight`: the value of the Hodge–Tate map on a Hodge class comes
  from a vector of weight `h`, naturally in maps to `Y`.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test c: a non-empty family of cells, whose product is the ring
  `c.ProdRing`, with a ring map from O_C, the integers of ℂ_p, to that product.
* `New.Variety.PadicTest.twist`: For g in G_p, the endofunctor of p-adic tests that keeps the ring
  and precomposes its structure map O_C → c.ProdRing with the action of g.

## Relation to the literature

Known result: The primitive comparison theorem and the period isomorphism. Here coefficients are
constant, schemes are proper and charted (`New.Variety.IsCharted`), cohomology is taken on test
rings, and the maximal ideal is put into the coefficients. The result is deduced from the duality
comparison on products of projective lines, without almost finiteness. Source: P. Scholze, p-adic
Hodge theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method,
B. Zavyalov, Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and
Appl. 1.3.4; Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. The target here
is cohomology on test rings, which is not identified with étale cohomology. Only the natural
multiplicative map into the part of weight h is built, from the torsor of lifts modulo the square of
the kernel of Fontaine's map, and bijectivity is not proved. Source: Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; the construction follows Bhatt, The
Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.
-/

@[expose] public section

/-!
## The period map on p-adic tests

The period map compares the geometric `p`-adic cohomology `New.Variety.ellAdicCohom R Ω n` of an
`R`-scheme `Y`, extended to a period ring `K`, with the cohomology of the points of `Y` in `p`-adic
tests (`New.Variety.PadicTest`, `New.Variety.testPoints`) with coefficients `Ψ`. Here `θ` identifies
`Ψ c` with `K ⊗_S (S ⊗_{A_inf} W(c^♭))^`, the hat denoting `p`-adic completion, for an
`A_inf`-algebra `S`.
-/

namespace New.Variety

open CategoryTheory TensorProduct Function AlgebraicGeometry Functor AlgebraTensorModule Period
  Comparison PadicTest ModuleCat.Algebra Module

section PublicDefs

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n : ℕ)
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))

/-- The identity of a test is a map of `R`-algebras to its twist by `j g`. Here
`algFunctor ⋙ restrictAlg R OC` sends a test `c` to the ring `c.ProdRing`, made an `R`-algebra
through `R → O_C`. -/
noncomputable def toTwistAlg (g : Γ) :
    algFunctor ⋙ restrictAlg R OC ⟶ PadicTest.twist (j g) ⋙ algFunctor ⋙ restrictAlg R OC where
  -- `g` fixes the image of `R` in `Ω`, so `j g` fixes its image in `OC`.
  app c := CommAlg.homOfRingHom (RingHom.id ((algFunctor ⋙ restrictAlg R OC).obj c)) fun z ↦
    congrArg c.structureMap (Subtype.ext (by
      simp only [← he, MulSemiringAction.toRingHom_apply, OC.coe_smul,
        UniformSpace.Completion.algEquiv_smul_coe, hj, smul_algebraMap]))

/-- A point of `Y` in a test is a point of `Y` in the twist of the test by `j g`. -/
noncomputable def toTwistPoints (g : Γ) (Y : Over (Spec R)) :
    testPoints.obj Y ⟶ PadicTest.twist (j g) ⋙ testPoints.obj Y :=
  whiskerRight (toTwistAlg he hj g) (algPointsOf R R Y)

/-- `ℚ_p` is a localization of `ℤ_p`, so the two scalar actions on `K ⊗ M` agree. -/
instance (M : ModuleCat ℚ_[p]) : CompatibleSMul ℤ_[p] ℚ_[p] K M :=
  IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors _) ..

section

variable {K n}

/-- The element `θ (a ⊗ 1 ⊗ w)` of `Ψ c`, for `a` in `K` and a Witt vector `w` over the tilt of
the test `c`. -/
noncomputable abbrev periodTmul (c : PadicTest) (a : K) (w : WittVector p c.TiltRing) : Ψ.obj c :=
  θ.hom.app c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w))

/-- The map of coefficients `β`, from the twist of `Ψ` by `g` to `Ψ`, acts as `σ` on the elements
`θ (a ⊗ 1 ⊗ w)`, where `w` is a Witt vector whose coordinates are fixed by Frobenius.
`moduleCoeff Ψ` is `Ψ` with values lifted by `ULift`, and `⟨_⟩` wraps an element of `Ψ c`. -/
def ActsAsOnFrobeniusFixed (g : Gp p) (β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (σ : K → K) : Prop :=
  ∀ (c : PadicTest) (a : K) (w : WittVector p c.TiltRing), (∀ i : ℕ, w.coeff i ^ p = w.coeff i) →
    β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w⟩ = ⟨periodTmul θ c (σ a) w⟩

/-- A `p`-adic period map: `K`-linear maps `J Y` from `K ⊗ V^n(Y)` to `H^n` of the points of `Y`
in tests, with coefficients `Ψ`, that are natural, Galois equivariant and bijective on proper
charted `Y`. Here `V^n(Y)` is the geometric `p`-adic cohomology `ellAdicCohom R Ω n` of `Y`. -/
structure IsPadicPeriodMap
    (J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n) : Prop where
  /-- `J` commutes with the pull-back along `f : W ⟶ Y`. -/
  natural (W Y : Over (Spec R)) (f : W ⟶ Y) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J W ((((ellAdicCohom R Ω n).map f.op).hom.restrictScalars ℤ_[p]).baseChange K x) =
      H.map (moduleCoeff Ψ) (freeAb.map (testPoints.map f)) n (J Y x)
  /-- `J` carries `σ ⊗ g` to the pull-back along `β` and the twist by `j g`, if `β` acts as `σ`. -/
  equivariant (Y : Over (Spec R)) (g : Γ) (σ : K →ₗ[ℤ_[p]] K)
    (β : PadicTest.twist (j g) ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (hβ : ActsAsOnFrobeniusFixed θ (j g) β σ) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J Y (TensorProduct.map σ
        ((ellAdicCohom.galoisAction R Ω Γ Y n g).restrictScalars ℤ_[p]) x) =
      (Comparison.of (PadicTest.twist (j g)) β).pull (freeAbMap (toTwistPoints he hj g Y)) n
        (J Y x)
  /-- `J Y` is bijective if `Y` is proper and charted over `Ω`. -/
  bijective (Y : Over (Spec R)) [IsCharted Y Ω] [IsProper Y.hom] : Bijective (J Y)

end

end PublicDefs

section PeriodMapAux

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K} (n : ℕ)

/-- The cohomological comparison `w ↦ γ (b ⊗ w)` attached to `γ` and `b : K`. -/
private noncomputable abbrev periodCmp
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ) (b : K) :
    Comparison ellAdicCoeff (moduleCoeff Ψ) :=
  ⟨genericTest, whiskerLeft genericTest (tensorWith.mk K b _) ≫ coeffMap γ⟩

omit [Algebra R OC] [Algebra R Ω] [Algebra ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] in
/-- Let `γ` send `a ⊗ x` to `θ (a ⊗ 1 ⊗ w)`, where `w` is the Witt vector over the tilt obtained
from `x`, and let `β` act as `σ` on the elements `θ (a ⊗ 1 ⊗ w)` with `w` fixed by Frobenius
(`ActsAsOnFrobeniusFixed`). Then the comparison `x ↦ γ (σ a ⊗ x)` is the comparison
`x ↦ γ (a ⊗ x)` followed by `β`, since Witt vectors of locally constant `𝔽_p`-valued functions are
fixed by Frobenius. -/
private lemma coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed [Algebra S K]
    (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (hγ : ∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
      γ.app c (a ⊗ₜ x) =
        θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
          (WittVector.map (locConstToTilt.app c).hom.toRingHom x)))
    {g : Gp p} {σ : K →ₗ[ℤ_[p]] K} {β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ}
    (hβ : ActsAsOnFrobeniusFixed θ g β σ) (a : K) :
    (periodCmp K γ (σ a)).coeffHom =
      ((periodCmp K γ a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom := by
  ext c ⟨w⟩
  let w' : WittVector p c.TiltRing := WittVector.map (locConstToTilt.app c).hom.toRingHom w
  have h_frob (i : ℕ) : w'.coeff i ^ p = w'.coeff i :=
    (map_pow ..).symm.trans (congrArg _ (LocallyConstant.ext fun _ ↦ ZMod.pow_card _))
  have h_acts : β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w'⟩ =
      ⟨periodTmul θ c (σ a) w'⟩ := hβ c a w' h_frob
  -- both sides are `θ (σ a ⊗ 1 ⊗ w')`: the left one by `hγ`, the right one by `hγ` and `hβ`
  have h_lhs : (periodCmp K γ (σ a)).coeffHom.app c ⟨w⟩ = ⟨periodTmul θ c (σ a) w'⟩ :=
    congrArg ULift.up (hγ c (σ a) w)
  have h_rhs : ((periodCmp K γ a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom.app c ⟨w⟩ =
      β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w'⟩ :=
    congrArg (β.app c) (congrArg ULift.up (hγ (PadicTest.twist g c) a w))
  exact h_lhs.trans (h_rhs.trans h_acts).symm

omit [Algebra R OC] in
/-- Identification `K ⊗_{ℤ_p} (ℚ_p ⊗_{ℤ_p} H^n(Y_Ω, ℤ_p)) ≃ₗ[K] K ⊗_{ℤ_p} H^n(Y_Ω, ℤ_p)`. -/
private noncomputable def periodEquiv (Y : Over (Spec R)) :=
  equivOfCompatibleSMul ℚ_[p] ℤ_[p] K K (ellAdicCohom R Ω n ⟨Y⟩) ≪≫ₗ cancelBaseChange ..

/-- Passage from `R`-points of `Y` in `p`-adic tests to `Ω`-points on generic fibres. -/
@[irreducible] private noncomputable def periodPointsMap [Algebra Ω ℂ_[p]]
    (he' : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r)
    (Y : Over (Spec R)) :
    freeAb (testPoints Y) ⟶ genericTest ⋙ freeAb (testIncl ⋙ geomPoints R Ω Y) :=
  freeAbMap (toGenericPoints Ω he' Y ≫ whiskerLeft _ (whiskerLeft _ (algToBaseChange Ω Y)))

/-- The `K`-linear period map `K ⊗ V^n(Y) → H^n(ℤ[Y(B)], Ψ)` attached to `γ`. -/
@[irreducible] private noncomputable def periodLinearMap [Algebra Ω ℂ_[p]]
    (he' : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r)
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (Y : Over (Spec R)) :
    K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n :=
  pullₗ γ (periodPointsMap he' Y) n ∘ₗ
    baseChangeMap K K (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y))
      (asModules (wittLocConst p)) n ∘ₗ (periodEquiv K n Y).toLinearMap

/-- On a pure tensor `a ⊗ x`, `periodLinearMap` pulls `x` back along `periodCmp K γ a`. -/
private lemma periodLinearMap_tmul [Algebra Ω ℂ_[p]]
    (he' : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r)
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (Y : Over (Spec R)) (a : K)
    (x : H (freeAb (testIncl ⋙ geomPoints R Ω Y)) ellAdicCoeff n) :
    periodLinearMap K n he' γ Y ((periodEquiv K n Y).symm (a ⊗ₜ x)) =
      (periodCmp K γ a).pull (periodPointsMap he' Y) n x := by
  unfold periodLinearMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact (pull_push ⟨_, _⟩ (h := rfl) ..).trans (Abelian.Ext.comp_mk₀_id _)

/-- Naturality of `periodPointsMap` in `f : W ⟶ Y`. -/
private lemma periodPointsMap_natural [Algebra Ω ℂ_[p]]
    (he' : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r)
    {W Y : Over (Spec R)} (f : W ⟶ Y) :
    freeAb.map (testPoints.map f) ≫ periodPointsMap he' Y =
      periodPointsMap he' W ≫
        whiskerLeft genericTest (freeAb.map (whiskerLeft testIncl ((geomPoints R Ω).map f))) := by
  unfold periodPointsMap
  exact freeAb.hom_ext fun _ _ ↦
    congrArg FreeAddCommGroup.of (baseChangeOf.ext rfl fun _ ↦ rfl)

/-- Naturality of `periodLinearMap` in `f : W ⟶ Y`. -/
private lemma periodLinearMap_natural [Algebra Ω ℂ_[p]]
    (he' : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r)
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (W Y : Over (Spec R)) (f : W ⟶ Y) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    periodLinearMap K n he' γ W
        ((((ellAdicCohom R Ω n).map f.op).hom.restrictScalars ℤ_[p]).baseChange K x) =
      H.map (moduleCoeff Ψ) (freeAb.map (testPoints.map f)) n (periodLinearMap K n he' γ Y x) := by
  obtain ⟨x, rfl⟩ := (periodEquiv K n Y).symm.surjective x
  induction x with
  | add x y hx hy =>
    rw [LinearEquiv.map_add, LinearMap.map_add, LinearMap.map_add, hx, hy, LinearMap.map_add,
      AddMonoidHom.map_add]
  | tmul a x =>
    rw [periodLinearMap_tmul]
    exact (periodLinearMap_tmul K n he' γ W a (x.map _ _ n)).trans
      (map_pull_eq_pull_map (periodPointsMap_natural he' f) n x).symm

/-- Galois equivariance of `periodLinearMap`. -/
private lemma periodLinearMap_equivariant [Algebra S K]
    (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)
    {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
    {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (hγ : ∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
      γ.app c (a ⊗ₜ x) =
        θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
          (WittVector.map (locConstToTilt.app c).hom.toRingHom x)))
    (Y : Over (Spec R)) (g : Γ) (σ : K →ₗ[ℤ_[p]] K)
    (β : PadicTest.twist (j g) ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (hβ : ActsAsOnFrobeniusFixed θ (j g) β σ) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    let _ : Algebra Ω ℂ_[p] := ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e).toAlgebra
    periodLinearMap K n he γ Y (TensorProduct.map σ
        ((ellAdicCohom.galoisAction R Ω Γ Y n g).restrictScalars ℤ_[p]) x) =
      (Comparison.of (PadicTest.twist (j g)) β).pull (freeAbMap (toTwistPoints he hj g Y)) n
        (periodLinearMap K n he γ Y x) := by
  intro _
  obtain ⟨x, rfl⟩ := (periodEquiv K n Y).symm.surjective x
  induction x with
  | add x y hx hy =>
    rw [LinearEquiv.map_add, LinearMap.map_add, LinearMap.map_add, hx, hy, LinearMap.map_add,
      AddMonoidHom.map_add]
  | tmul a x =>
    refine (periodLinearMap_tmul K n he γ Y (σ a) (x.map _ _ n)).trans
      (.trans ?_ ((pull_trans x).symm.trans
        (congrArg ((Comparison.of (PadicTest.twist (j g)) β).pull
          (freeAbMap (toTwistPoints he hj g Y)) n)
          (periodLinearMap_tmul K n he γ Y a x).symm)))
    refine (congrArg (fun φ ↦ Comparison.pull ⟨_, φ⟩ _ n _)
      (coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed K θ γ hγ hβ a)).trans ?_
    refine (map_pull_eq_pull_map (a' := 𝟙 _) ((Category.id_comp _).trans (.symm ?_)) n
      x).symm.trans (H.map_id ..)
    unfold periodPointsMap
    refine freeAb.hom_ext fun c y ↦
      congrArg FreeAddCommGroup.of (baseChangeOf.ext (congrArg ULift.up ?_) fun z ↦ ?_)
    · exact Spec.map_comp_assoc (𝟙 _) (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) _
    · exact .symm ((c.genericStructureMap_twist (j g) _).trans (congrArg c.genericStructureMap
        ((UniformSpace.Completion.algEquiv_smul_coe ..).trans (congrArg _ (hj ..)))))

end PeriodMapAux

section ExistsPeriodMap

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n : ℕ)
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))

/-- Let `(S, K)` be a period ring pair (`New.Variety.IsPeriodRingPair`: `S` is a `p`-torsion-free,
`p`-adically complete `A_inf`-algebra in which `p` divides `ξ`, and `τ` is a unit in `K`), with `K`
flat over `S`. Let `Ψ` be a functor from `p`-adic tests `B` to `K`-modules, identified by `θ` with
`K ⊗_S (p-adic completion of S ⊗_{A_inf} W(B^♭))`. Let `e : Ω →+* ℚ̄_p` agree with `R → O_C` on `R`,
and let `j : Γ → G_p` satisfy `j g (e x) = e (g • x)`. Then there are `K`-linear maps `J Y` from
`K ⊗ V^n(Y)` to `H^n` of `ℤ[Y(B)]` (the `R`-points of `Y` in tests), with coefficients `Ψ`, that
form a `p`-adic period map (`IsPadicPeriodMap`): natural in `Y`, Galois equivariant, and bijective
for proper charted `Y`. -/
lemma exists_period_map [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] [IsScalarTower ℤ_[p] S K]
    [Flat S K] (hS : IsPeriodRingPair p S K) :
    ∃ J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n, IsPadicPeriodMap he θ hj J := by
  obtain ⟨γ, hγ, hγ_bij⟩ := exists_primitive_period_comparison K θ hS
  algebraize [(algebraMap (PadicAlgCl p) ℂ_[p]).comp e]
  refine ⟨periodLinearMap K n he γ, periodLinearMap_natural K n he γ,
    periodLinearMap_equivariant K n θ he hj γ hγ, fun Y _ _ ↦ ?_⟩
  obtain ⟨h_geo, -, h_prim⟩ :=
    finite_and_primitive_comparison Ω (isAcyclicOnPerfect_almostCoeff hS.pFlat_smul_eq_zero) Y
  have h_pts : HasFlatBaseChange (freeAb (testPoints Y)) :=
    (isAffinelyCovered_algPointsOf (ι := algFunctor) (fun c ↦ c.isTest.isComparableRing)
      Y).hasFlatBaseChange
  unfold periodLinearMap periodPointsMap
  exact (hγ_bij h_geo h_pts finite_padic_cohomology (h_prim he) n).comp
    ((h_geo ..).comp (periodEquiv K n Y).bijective)

end ExistsPeriodMap

end New.Variety

/-! ## Hodge–Tate weights of values of the Hodge–Tate map -/

section HodgeTateVectors

open CategoryTheory AlgebraicGeometry New Period IsScalarTower Variety PadicTest freeAb H
  PairRestrictBijective ModuleCat.Algebra
open scoped TensorProduct

/-- Under Fontaine's identification `θ` of the period algebra with `c[1/p]`, `twistGenericCoeff g`
acts on Frobenius-fixed Witt vectors as the Galois action of `g` on `ℂ_[p]`. -/
private lemma hodgeTate_actsAs_generic {p : ℕ} [ThePrime p] [Algebra ℤ_[p] OC]
    {θ : asModules (tilt ⋙ periodAlg OC) ⋙ tensorWith ℂ_[p] ℂ_[p] ≅ asModules genericAlg}
    (hθ : ∀ (c : PadicTest) (a : ℂ_[p]) (w : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)),
      θ.hom c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w)) =
        c.genericStructureMap a * algebraMap c.ProdRing c.GenericRing
          (WittVector.fontaineTheta c.ProdRing p w))
    (g : Gp p) :
    ActsAsOnFrobeniusFixed θ g (twistGenericCoeff g)
      ((MulSemiringAction.toAlgAut (Gp p) ℤ_[p] ℂ_[p] g).toLinearMap) :=
  fun c a w _ ↦
    (congrArg (fun t ↦ (twistGenericCoeff g).app c ⟨t⟩)
      ((hθ ((PadicTest.twist g).obj c) a w).trans
        (congrArg (· * _) (c.genericStructureMap_twist g a)))).trans
          (congrArg ULift.up (hθ c _ w).symm)

/-- Functoriality of cohomology pull-back along a commuting square of `toGenericPoints` maps. -/
private lemma hodgeTate_natural_aux {p : ℕ} {R : CommRingCat} {E k : Type} [Field k] [Field E]
    [EmbeddedInQpBar p k] [Algebra R OC] [Algebra R E] [Algebra E k]
    {W Y : Over (Spec R)} (u : W ⟶ Y) (n : ℕ)
    (τW : freeAb.obj (testPoints.obj W) ⟶
      genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R W))
    (τY : freeAb.obj (testPoints.obj Y) ⟶
      genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Y))
    (hτ : freeAb.map (testPoints.map u) ≫ τY =
      τW ≫ Functor.whiskerLeft genericOver
        (Functor.whiskerLeft (restrictAlg E k) (freeAb.map ((algPoints E R).map u))))
    (ξ : H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Y)) genericCoeff n) :
    H.map genericCoeff (freeAb.map (testPoints.map u)) n (H.map genericCoeff τY n ξ) =
      H.map genericCoeff τW n
        (H.map genericCoeff (Functor.whiskerLeft genericOver
          (Functor.whiskerLeft (restrictAlg E k) (freeAb.map ((algPoints E R).map u)))) n ξ) :=
  (map_comp _ τY ξ).symm.trans ((congrArg (H.map genericCoeff · n ξ) hτ).trans (map_comp τW _ ξ))

/-- Let `Y`, `W` be proper over `R`, with `Y` smooth of relative dimension `d` and charted over `Ω`.
Let `E` be a field between `R` and `Ω` that is mapped to `k ⊆ ℚ̄_p`, and `A` a subring of `Ω`
containing the image of `R`. Let `e : Ω → ℚ̄_p` be a `p`-adic place embedding for `A` over `E`
(`New.GaloisRep.PadicPlaceEmbedding`) agreeing with `E → k → ℚ̄_p` on `E`, and `ε` a section of
`k → ℚ̄_p`. Take any `h` and a Hodge class `x` of degree `q` of `Y` over `E` (in Ext^q from
`(S, M) ↦ ℤ[Y(S ⊕ M)]` to `(S, M) ↦ ⋀_S M`). Then there are a vector `v` of `ℂ_p ⊗ V^(q+h)(Y)` and
an `ε`-semilinear map `Θ` from `ℂ_p ⊗ V^(q+h)(W)` to cohomology on pairs with coefficients `S[1/p]`
(`PairH`) such that: (a) `v` has Hodge–Tate weight `h` for the decomposition group of `A` in
`Gal(Ω/E)`; (b) `hodgeTateMap h (u^* x) = Θ (u^* v)` for all `u : W ⟶ Y`, where `hodgeTateMap h`
pulls back along `B_{S,M} → T ⊕ M` and applies the `h`-th power of the contraction class. -/
lemma New.Variety.exists_hasHodgeTateWeight {p h : ℕ} {R : CommRingCat} {E k : Type} [Field k]
    [Field E] [EmbeddedInQpBar p k] [Algebra R Ω] [Algebra R E] [Algebra E k] [Algebra E Ω]
    [IsScalarTower R E Ω] {Y : Over (Spec R)} [IsCharted Y Ω] [IsProper Y.hom] {A : ClosurePlace}
    [I : GaloisRep.PadicPlaceEmbedding E A p] (hR : ∀ r : R, algebraMap R Ω r ∈ A)
    (he_compat : ∀ x : E, algebraMap k (PadicAlgCl p) (algebraMap E k x) = I.e (algebraMap E Ω x))
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom] (ε : PadicAlgCl p →+* k)
    (hε_section : ∀ z : PadicAlgCl p, algebraMap k (PadicAlgCl p) (ε z) = z)
    {W : Over (Spec R)} [IsProper W.hom] {q : ℕ}
    (x : HodgeH (freeAb.obj ((algPoints E R).obj Y)) q) :
    ∃ v : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨Y⟩,
      ∃ Θ : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨W⟩ →ₛₗ[ε]
        PairH (restrictAlg E k ⋙ freeAb.obj (algPointsOf E R W)),
      -- (a) `v` has Hodge–Tate weight `h` under the decomposition group of `A`
      HasHodgeTateWeight (ellAdicCohom.galoisAction R Ω (decompGroup Gal(Ω/E) A) Y (q + h)) h v ∧
      -- (b) `Θ` sends the pull-back of `v` along any `u` to `hodgeTateMap h` of the pull-back of
      -- `x`
      ∀ u : W ⟶ Y, hodgeTateMap h (x.map (freeAb.map ((algPoints E R).map u))).baseChange =
        Θ ((((ellAdicCohom R Ω (q + h)).map u.op).hom.restrictScalars ℤ_[p]).baseChange ℂ_[p]
          v) := by
  obtain ⟨e, ⟨rfl, hj⟩, _⟩ := I
  obtain ⟨θ, hθ⟩ := exists_periodAlg_iso_genericAlg
  algebraize [theta.comp (algebraMap ℤ_[p] _), (algebraMap E k).comp (algebraMap R E),
    (.codRestrict (.comp (algebraMap ..) (e.comp _)) _ (by simpa) : R →+* OC)]
  have := IsScalarTower.of_algebraMap_eq (R := ℤ_[p]) (S := OC) (A := ℂ_[p]) fun z ↦
    ((OC.toPadicIntAlgHom _).commutes z).symm
  obtain ⟨J, J_nat, J_twist, J_bij⟩ :=
    exists_period_map (R := R) (fun _ ↦ rfl) _ θ (q + h) hj isPeriodRingPair_OC
  have h_compat (r : R) : algebraMap k ℂ_[p] (algebraMap R k r) = algebraMap R OC r := by
    have h_e : algebraMap k (PadicAlgCl p) (algebraMap E k (algebraMap R E r)) =
        e (algebraMap R Ω r) := by
      rw [he_compat, ← algebraMap_apply R E Ω r]
      rfl
    exact congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) h_e
  let B (Z' : Over (Spec R)) [IsProper Z'.hom] :
      H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Z')) genericCoeff (q + h) ≃ₗ[k] _ :=
    .ofBijective (mapₗ ..)
      (IsCohomEquiv.of_bijective (p := toGenericPoints k h_compat Z')
        (fun c ↦ c.bijective_generic_points) (q + h))
  have J_semi (Z' : Over (Spec R)) (z : PadicAlgCl p)
      (y : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨Z'⟩) : J Z' (z • y) = ε z • J Z' y := by
    have h_scalar : algebraMap k ℂ_[p] (ε z) = algebraMap (PadicAlgCl p) ℂ_[p] z :=
      congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (hε_section z)
    change J Z' (z • y) = algebraMap k ℂ_[p] (ε z) • J Z' y
    rw [h_scalar, ← (J Z').map_smul, _root_.algebraMap_smul]
  have h_den : PairRestrictBijective (restrictAlg E k ⋙ freeAb (algPointsOf E R Y)) :=
    (hasAtlas_algPointsOf d).isChartCovered.pairRestrictBijective
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Y))
      genericCoeff (q + h), hodgeTateMap h x.baseChange = restrictToPairs (n := q + h) ξ :=
    h_den.exists_hodgeTateMap_eq h _
  obtain ⟨v, hv⟩ := (J_bij Y).surjective (B Y ξ)
  let τ (Z' : Over (Spec R)) : freeAb.obj (testPoints.obj Z') ⟶
      genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Z') :=
    freeAb.map (toGenericPoints k h_compat Z')
  refine ⟨v, restrictToPairs ∘ₛₗ (B W).symm.comp ⟨(J W).toAddHom, J_semi W⟩,
    fun g ↦ (J_bij Y).injective ?_, fun u ↦ ?_⟩
  · have h_fix (z : E) : toGp g (algebraMap k _ (algebraMap E k z)) =
        algebraMap k _ (algebraMap E k z) := by simp only [he_compat, hj, smul_algebraMap]
    calc
      _ = (Comparison.of _ (twistGenericCoeff (toGp g))).pull
          (freeAbMap (toTwistPoints (fun _ ↦ rfl) hj g Y)) (q + h) (J Y v) :=
        J_twist Y g _ (twistGenericCoeff _) (hodgeTate_actsAs_generic hθ (toGp g)) v
      _ = B Y (ε (algebraMap _ _ (cyclotomicGp (toGp g)⁻¹).val) ^ h • ξ) := by
        have h_weight := h_den.injective_restrictToPairs
          (hodgeTateMap_galois_twist h_fix hξ (hε_section _))
        rw [hv]
        refine (Comparison.map_pull_eq_pull_map (hom_ext fun c _ ↦ ?_) ..).symm.trans
          (congrArg (B Y) h_weight)
        refine congrArg FreeAddCommGroup.of (congrArg ULift.up (Over.OverMorphism.ext ?_))
        exact
          (Spec.map_comp_assoc (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) (𝟙 _)
            _).symm.trans
          (Spec.map_comp_assoc (𝟙 _) (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) _)
      _ = J Y ((cyclotomicGp (toGp g) ^ (-h : ℤ)).val • v) := by
        simp only [map_inv, map_units_inv, map_inv₀, inv_pow, map_smul, zpow_neg, zpow_natCast,
          Units.inv_pow_eq_pow_inv, algebra_compatible_smul (PadicAlgCl p), map_pow,
          Algebra.algebraMap_self, RingHom.id_apply, J_semi, hv]
  · simp only [HodgeH.baseChange_map, hodgeTateMap_map, hξ, ← restrictToPairs_map, J_nat, hv,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_mk, LinearMap.coe_toAddHom]
    rw [(B W).symm_apply_eq.mpr]
    exact hodgeTate_natural_aux u (q + h) (τ W) (τ Y) (hom_ext fun _ _ ↦ rfl) ξ

end HodgeTateVectors
