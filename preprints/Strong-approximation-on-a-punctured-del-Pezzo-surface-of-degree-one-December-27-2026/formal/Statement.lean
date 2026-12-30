import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Trace.Defs

/-! Coordinate presentation of Problem.md. See Model.md for the translation. -/

noncomputable section
namespace Research

open MvPolynomial NumberField Filter

abbrev Form (K : Type) [Field K] := MvPolynomial (Fin 4) K

variable {K L : Type} [Field K] [Field L]

/-- Short Weierstrass presentation in weights 1,1,2,3. -/
def Weierstrass (H : Form K) : Prop :=
  ∃ A B : MvPolynomial (Fin 2) K, A.IsHomogeneous 4 ∧ B.IsHomogeneous 6 ∧
    H = X 3 ^ 2 - (X 2 ^ 3 + rename ![0, 1] A * X 2 + rename ![0, 1] B)

/-- A homogeneous representative, retained with its full scaling freedom. -/
structure Pt (H : Form K) (e : K →+* L) where
  t : Fin 4 → L
  nz : t ≠ 0
  eqn : eval₂ e t H = 0

abbrev RatPt (H : Form K) := Pt H (RingHom.id K)
abbrev GeoPt (H : Form K) := Pt H (algebraMap K (AlgebraicClosure K))

def SmoothCone (H : Form K) : Prop :=
  ∀ x : GeoPt H, ∃ i : Fin 4,
    eval₂ (algebraMap K (AlgebraicClosure K)) x.t (pderiv i H) ≠ 0

/-- All sections of weight three give these projective coordinates. -/
def basis3 (K : Type) [Field K] : Fin 7 → Form K :=
  ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3, X 0 * X 2, X 1 * X 2, X 3]

variable {H : Form K} {e : K →+* L}

def coords (x : Pt H e) : Fin 7 → L := fun i ↦ eval₂ e x.t (basis3 K i)

def localize (e : K →+* L) (x : RatPt H) : Pt H e :=
  ⟨e ∘ x.t, fun he ↦ x.nz (funext fun i ↦
    e.injective ((congrFun he i).trans (map_zero e).symm)),
    (eval₂_comp_left e (RingHom.id K) x.t H).symm.trans
      ((congrArg e x.eqn).trans (map_zero e))⟩

theorem coords_localize (e : K →+* L) (x : RatPt H) :
    coords (localize e x) = e ∘ coords x :=
  funext fun i ↦ (eval₂_comp_left e (RingHom.id K) x.t (basis3 K i)).symm

def Apart {F : Type} [Field F] {n : ℕ} (x p : Fin n → F) : Prop :=
  ∃ i j, x i * p j - x j * p i ≠ 0

def Separate {M : Type} [NormedField M] {n : ℕ} (x p : Fin n → M) : Prop :=
  ∃ i j, x i * p j - x j * p i ≠ 0 ∧
    ∀ a b, ‖x a * p b‖ ≤ ‖x i * p j - x j * p i‖

theorem apart_map {n : ℕ} {x p : Fin n → K} (e : K →+* L) (h : Apart x p) :
    Apart (e ∘ x) (e ∘ p) :=
  let ⟨i, j, hne⟩ := h
  have he : e (x i * p j - x j * p i) = e (x i) * e (p j) - e (x j) * e (p i) :=
    (map_sub e _ _).trans (congrArg₂ (· - ·) (map_mul e _ _) (map_mul e _ _))
  ⟨i, j, fun hz ↦ hne (e.injective (he.trans (hz.trans (map_zero e).symm)))⟩

/-- Usual projective opens pulled back to homogeneous representatives. -/
instance pointTopology [TopologicalSpace L] : TopologicalSpace (Pt H e) :=
  TopologicalSpace.generateFrom {W | ∃ O : Set (Fin 7 → L), IsOpen O ∧
    (∀ x ∈ O, ∀ c : L, c ≠ 0 → (fun i ↦ c * x i) ∈ O) ∧ coords ⁻¹' O = W}

def punctured (p : RatPt H) (e : K →+* L) : Set (Pt H e) :=
  {x | Apart (coords x) (e ∘ coords p)}

abbrev UPt (p : RatPt H) := {x : RatPt H // Apart (coords x) (coords p)}

def localizeU (p : RatPt H) (e : K →+* L) (x : UPt p) : punctured p e :=
  ⟨localize e x.val, (congrArg (fun z ↦ Apart z (e ∘ coords p))
    (coords_localize e x.val)).mpr (apart_map e x.property)⟩

/-- A finite family of pairs of homogeneous polynomials on projective 6-space. -/
abbrev Charts (K : Type) [Field K] := Set (Fin 2 → MvPolynomial (Fin 7) K)

def line (u : Option L) : Fin 2 → L :=
  match u with
  | none => ![1, 0]
  | some t => ![t, 1]

def Same {n : ℕ} (a b : Fin n → L) : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ i, a i = c * b i

def InFibre (C : Charts K) (x : GeoPt H) (u : Option (AlgebraicClosure K)) : Prop :=
  ∃ g ∈ C, Same (fun j ↦ eval₂ (algebraMap K (AlgebraicClosure K)) (coords x) (g j))
    (line u)

/-- Over the algebraic closure, a projective parametrization of the whole fibre. -/
def RationalFibre (H : Form K) (C : Charts K) (u : Option (AlgebraicClosure K)) : Prop :=
  ∃ g : Fin 7 → MvPolynomial (Fin 2) (AlgebraicClosure K),
    (∀ i, (g i).IsHomogeneous 6) ∧
    (∀ t : Option (AlgebraicClosure K), ∃ x : GeoPt H, InFibre C x u ∧
      Same (fun i ↦ eval (line t) (g i)) (coords x)) ∧
    (∀ x : GeoPt H, InFibre C x u → ∃ t : Option (AlgebraicClosure K),
      Same (fun i ↦ eval (line t) (g i)) (coords x))

def ConicFibration (H : Form K) (C : Charts K) : Prop :=
  C.Finite ∧ (∀ g ∈ C, ∃ d : ℕ, ∀ i, (g i).IsHomogeneous d) ∧
  (∀ x : GeoPt H, ∃! u, InFibre C x u) ∧
  (∀ᶠ u in cofinite, RationalFibre H C u)

def PositiveIntersection (H : Form K) (C D : Charts K) : Prop :=
  ∀ u v : Option (AlgebraicClosure K), ∃ x : GeoPt H, InFibre C x u ∧ InFibre D x v

variable [NumberField K]

/-- S records its finite places only. No infinite places occur in the product. -/
abbrev Off (S : Set (FinitePlace K)) := {v : FinitePlace K // v ∉ S}

variable {S : Set (FinitePlace K)}

abbrev emb (v : Off S) := algebraMap K v.val.val.Completion

def diagX (S : Set (FinitePlace K)) (x : RatPt H) (v : Off S) : Pt H (emb v) :=
  localize (emb v) x

def diagU (S : Set (FinitePlace K)) (p : RatPt H) (x : UPt p) (v : Off S) :
    punctured p (emb v) := localizeU p (emb v) x

/-- Distinct reductions in the projective model. -/
def integralU (p : RatPt H) (v : Off S) : Set (punctured p (emb v)) :=
  {x | Separate (coords x.val) (emb v ∘ coords p)}

def StrongOff (S : Set (FinitePlace K)) (p : RatPt H) : Prop :=
  ∃ hd : ∀ x : UPt p, ∀ᶠ v : Off S in cofinite, diagU S p x v ∈ integralU p v,
    DenseRange (X := RestrictedProduct (fun v : Off S ↦ punctured p (emb v))
        (integralU p) cofinite)
      (fun x ↦ RestrictedProduct.mk (A := integralU p) (diagU S p x) (hd x))

def Target : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (FinitePlace K)), S.Finite →
    ∀ H : Form K, Weierstrass H → SmoothCone H →
    ∀ C D : Charts K, ConicFibration H C → ConicFibration H D →
    PositiveIntersection H C D →
    DenseRange (diagX (H := H) S) → ∀ p : RatPt H, StrongOff S p

end Research
end
