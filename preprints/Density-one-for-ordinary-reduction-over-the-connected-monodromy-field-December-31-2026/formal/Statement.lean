import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IntegralOfSmoothConnected
import ForMathlib.NumberTheory.ClassFieldTheory.Density.Basic
import ForMathlib.NumberTheory.PrimeIdealTheorem.Coeff
import ForMathlib.NumberTheory.PrimeIdealTheorem.Psi
import GaussianModel.Foundations.Integers.PrimeIntervals
import GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation
import GaussianModel.Foundations.Motives.GaloisMarks.LipschitzAverages
import GaussianModel.Foundations.Motives.Ramps.Defs
import GaussianModel.Foundations.Motives.Ramps.Main
import GaussianModel.Foundations.SlidingFunctions.Averages.Bounded
import GaussianModel.Foundations.SlidingFunctions.Averages.Defs
import GaussianModel.Foundations.SlidingFunctions.Averages.Laws
import GaussianModel.Foundations.SlidingFunctions.Averages.Main
import GaussianModel.Foundations.SlidingFunctions.Curves.Main
import GaussianModel.Foundations.SlidingFunctions.Defs
import GaussianModel.Foundations.SlidingFunctions.Digits.Carries
import GaussianModel.Foundations.SlidingFunctions.Digits.Gates
import GaussianModel.Foundations.SlidingFunctions.Digits.Main
import GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Main
import GaussianModel.Foundations.SlidingFunctions.Digits.Staircase
import GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import GaussianModel.Foundations.SlidingFunctions.Levels.Main
import GaussianModel.Foundations.SlidingFunctions.Systems.Levels
import GaussianModel.Foundations.SlidingFunctions.Values.Defs
import GaussianModel.Foundations.SlidingFunctions.Values.Main
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.NoetherianSpace
import Motives.AbelianVarieties.Shtukas.Galois.Frobenius
import Motives.AbelianVarieties.Weights.NumberField.GaloisGroup
import Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems
import Results.Clauses.AbelianVarieties.Endomorphisms.CharacteristicPolynomial
import Results.Clauses.AbelianVarieties.Endomorphisms.EndomorphismRing
import Results.Clauses.AbelianVarieties.Endomorphisms.FiniteSubgroupRank
import Results.Clauses.AbelianVarieties.Endomorphisms.GoodReduction
import Results.Clauses.AbelianVarieties.Endomorphisms.InfinitesimalPoints
import Results.Clauses.AbelianVarieties.Endomorphisms.Integrality
import Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Results.Clauses.AbelianVarieties.Endomorphisms.PowerSums
import Results.Clauses.AbelianVarieties.Endomorphisms.Resultant
import Results.Clauses.AbelianVarieties.Endomorphisms.Specialisation
import Results.Clauses.AbelianVarieties.Endomorphisms.TorsionCoordinates
import Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Results.Clauses.AbelianVarieties.Statements.GeometricHypotheses
import Results.Clauses.AbelianVarieties.WeilPairing.AdjointTrace
import Results.Clauses.IntegralRepresentations.PowerSums

/- The targets quantify over all number fields and group schemes in universe zero.
   The auxiliary prime is fixed to 101 for the connected-field specification. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField Filter
open scoped MonObj Topology
namespace OrdinaryGeometry

abbrev Base (R : Type) [CommRing R] : Scheme := Spec (CommRingCat.of R)

abbrev FinitePlace (L : Type) [Field L] [NumberField L] :=
  HeightOneSpectrum (𝓞 L)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def absNorm (v : FinitePlace L) : ℕ := Ideal.absNorm v.asIdeal

def count (S : Set (FinitePlace L)) (x : ℝ) : ℕ :=
  {v | v ∈ S ∧ (absNorm v : ℝ) ≤ x}.ncard

def NaturalOne (S : Set (FinitePlace L)) : Prop :=
  Tendsto (fun x : ℝ => (count S x : ℝ) / count (L := L) Set.univ x) atTop (𝓝 1)

/-- A smooth proper commutative group scheme with geometrically connected fibres. -/
def Abelian {R : Type} [CommRing R] (g : ℕ) (A : Over (Base R)) [GrpObj A] : Prop :=
  IsProper A.hom ∧ SmoothOfRelativeDimension g A.hom ∧
    GeometricallyConnected A.hom ∧ IsCommMonObj A

abbrev DVR (v : FinitePlace L) := Localization.AtPrime v.asIdeal

abbrev kbar (v : FinitePlace L) := AlgebraicClosure (IsLocalRing.ResidueField (DVR v))

def special (v : FinitePlace L) : Base (kbar v) ⟶ Base (DVR v) :=
  Spec.map (CommRingCat.ofHom ((algebraMap (IsLocalRing.ResidueField (DVR v)) (kbar v)).comp
    (IsLocalRing.residue (DVR v))))

def OrdinaryAt (v : FinitePlace L) (g : ℕ) (M : Over (Base (DVR v))) [GrpObj M] : Prop :=
  let p := ringChar (kbar v)
  Nat.card {x : Over.mk (special v) ⟶ M // x ^ p = 1} = p ^ g

def generic (v : FinitePlace L) : Base L ⟶ Base (DVR v) :=
  let f : DVR v →+* L :=
    IsLocalization.lift (M := v.asIdeal.primeCompl) (g := algebraMap (𝓞 L) L)
      (fun y => isUnit_iff_ne_zero.mpr fun h =>
        y.property ((IsFractionRing.to_map_eq_zero_iff.mp h).symm ▸ v.asIdeal.zero_mem))
  Spec.map (CommRingCat.ofHom f)

/-- Compare the two generic fibres as group schemes over the same base. -/
def ExtendsOver [Algebra K L] (A : Over (Base K)) [GrpObj A] (v : FinitePlace L)
    (M : Over (Base (DVR v))) [GrpObj M] : Prop :=
  let A' := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj A
  let M' := (Over.pullback (generic v)).obj M
  letI : GrpObj A' := Functor.grpObjObj
  letI : GrpObj M' := Functor.grpObjObj
  ∃ e : M' ≅ A', IsMonHom e.hom

def goodOrdinary [Algebra K L] (g : ℕ) (A : Over (Base K)) [GrpObj A] :
    Set (FinitePlace L) :=
  {v | ∃ (M : Over (Base (DVR v))) (_ : GrpObj M),
    Abelian g M ∧ ExtendsOver A v M ∧ OrdinaryAt v g M}

def PotentialDensityOne : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
    ∀ (A : Over (Base F)) [GrpObj A], Abelian g A →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
        (_ : FiniteDimensional F E),
        NaturalOne (goodOrdinary (L := E) g A) ∧
        NumberField.Set.HasDirichletDensity (goodOrdinary (L := E) g A) 1


variable {F : Type} [Field F] [NumberField F]

/-- A point of A over the algebraic closure, viewed over the base field. -/
abbrev geoSource (F : Type) [Field F] : Over (Base F) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))))

abbrev AutOver (F : Type) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

def onSource (σ : AutOver F) : geoSource F ⟶ geoSource F :=
  let f := algebraMap F (AlgebraicClosure F)
  let s := σ.toAlgHom.toRingHom
  have eq : s.comp f = f := RingHom.ext fun x => σ.commutes x
  Over.homMk (Spec.map (CommRingCat.ofHom s))
    ((Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom s)).symm.trans
      (congrArg Spec.map ((CommRingCat.ofHom_comp f s).symm.trans
        (congrArg CommRingCat.ofHom eq))))

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

abbrev Coordinates (g n : ℕ) := Fin (2*g) → ZMod (101^n)

def truncate {g : ℕ} (n : ℕ) (x : Coordinates g (n+1)) : Coordinates g n :=
  fun i => ZMod.castHom (pow_dvd_pow 101 (Nat.le_succ n)) (ZMod (101^n)) (x i)

/-- Compatible coordinates on every level, with the actual Galois action on
geometric torsion. The action is covariant on points. -/
structure TateCoordinates (A : Over (Base F)) [GrpObj A] (g : ℕ) where
  level (n : ℕ) : Coordinates g n ≃ {x : geoSource F ⟶ A // x ^ (101^n : ℕ) = 1}
  add (n : ℕ) (x y : Coordinates g n) :
    (level n (x+y)).val = (level n x).val * (level n y).val
  compat (n : ℕ) (x : Coordinates g (n+1)) :
    (level (n+1) x).val ^ (101 : ℕ) = (level n (truncate n x)).val
  matrix : AutOver F →* Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[101]
  action (σ : AutOver F) (n : ℕ) (x : Coordinates g n) :
    onSource σ ≫ (level n x).val =
      (level n (((matrix σ).map (PadicInt.toZModPow n)).mulVec x)).val

abbrev GeoScalar := AlgebraicClosure ℚ_[101]

/-- Matrix coordinates and inverse matrix coordinates give a closed affine
realization of GL. Omitting the inverse would take closure in matrix space. -/
abbrev Ambient (g : ℕ) :=
  PrimeSpectrum (MvPolynomial (Bool × Fin (2*g) × Fin (2*g)) GeoScalar)

variable {A : Over (Base F)} [GrpObj A] {g : ℕ}

def TateCoordinates.point (T : TateCoordinates A g) (σ : AutOver F) : Ambient g :=
  let values (s : Bool × Fin (2*g) × Fin (2*g)) : GeoScalar :=
    let τ := if s.1 then σ else σ⁻¹
    algebraMap ℚ_[101] GeoScalar ((T.matrix τ s.2.1 s.2.2 : ℤ_[101]) : ℚ_[101])
  let ev := MvPolynomial.eval values
  ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩

def TateCoordinates.connectedKernel (T : TateCoordinates A g) : Set (AutOver F) :=
  T.point ⁻¹' connectedComponentIn (closure (Set.range T.point)) (T.point 1)

def IsConnectedField (E : Type) [Field E] [Algebra F E] (A : Over (Base F))
    [GrpObj A] (g : ℕ) : Prop :=
  ∃ (T : TateCoordinates A g) (j : E →ₐ[F] AlgebraicClosure F),
    ∀ σ : AutOver F, (∀ a : E, σ (j a) = j a) ↔ σ ∈ T.connectedKernel

/-- The field condition is part of the conclusion, never a premise on A. -/
def ConnectedDensityOne : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 0 < d →
    ∀ (B : Over (Base K)) [GrpObj B], Abelian d B →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
        (_ : FiniteDimensional K E),
        IsConnectedField E B d ∧ NaturalOne (goodOrdinary (L := E) d B) ∧
        NumberField.Set.HasDirichletDensity (goodOrdinary (L := E) d B) 1

/-- The complement includes every finite place without good ordinary reduction. -/
def Negligible {E : Type} [Field E] [NumberField E] (S : Set (FinitePlace E)) : Prop :=
  Tendsto (fun x : ℝ => (count S x : ℝ) / (x / Real.log x)) atTop (𝓝 0)

/-- The extension is quantified before the limits, with the connected field
specified by the geometric component of the 101-adic Zariski closure. -/
def ConnectedOrdinaryReduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 0 < d →
    ∀ (B : Over (Base K)) [GrpObj B], Abelian d B →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
          (_ : FiniteDimensional K E),
        IsConnectedField E B d ∧ Negligible (goodOrdinary (L := E) d B)ᶜ ∧
        NaturalOne (goodOrdinary (L := E) d B) ∧
        NumberField.Set.HasDirichletDensity (goodOrdinary (L := E) d B) 1

end OrdinaryGeometry
end
