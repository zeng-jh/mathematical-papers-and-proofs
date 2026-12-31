import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/- EB01. Closed targets in a projective coordinate presentation over Qbar.
   The scope and the algebraic interpretation are documented in Independent.md. -/
noncomputable section
namespace Research
open Filter

abbrev Qbar := AlgebraicClosure ℚ
abbrev Coord (ι : Type) := ι → Qbar
abbrev Form (ι : Type) := MvPolynomial ι Qbar

variable {P ι : Type}

def SamePoint (x y : Coord ι) : Prop :=
  ∃ a : Qbar, a ≠ 0 ∧ x = a • y

def Vanishes (x : P → Coord ι) (V : Set P) (f : Form ι) : Prop :=
  ∀ p ∈ V, MvPolynomial.eval (x p) f = 0

def InClosure (x : P → Coord ι) (V : Set P) (z : Coord ι) : Prop :=
  ∀ (k : ℕ) (f : Form ι), f.IsHomogeneous k → Vanishes x V f →
    MvPolynomial.eval z f = 0

def ClosedIn (x : P → Coord ι) (V : Set P) : Prop :=
  ∀ p, InClosure x V (x p) → p ∈ V

def IrreducibleIn (x : P → Coord ι) (V : Set P) : Prop :=
  V.Nonempty ∧ ∀ S T : Set P, ClosedIn x S → ClosedIn x T →
    V ⊆ S ∪ T → V ⊆ S ∨ V ⊆ T

def segre (x y : Coord ι) : Coord (ι × ι) := fun ij ↦ x ij.1 * y ij.2

def addChart (f : ι → Form (ι × ι)) (x y : Coord ι) : Coord ι :=
  fun i ↦ MvPolynomial.eval (segre x y) (f i)

def RegularAddition [AddCommGroup P] (x : P → Coord ι) : Prop :=
  ∀ p q : P, ∃ (k : ℕ) (f : ι → Form (ι × ι)),
    (∀ i, (f i).IsHomogeneous k) ∧ addChart f (x p) (x q) ≠ 0 ∧
    ∀ a b : P, addChart f (x a) (x b) ≠ 0 →
      SamePoint (addChart f (x a) (x b)) (x (a + b))

/-- A nonempty principal open of coefficient matrices cuts out exactly D points. -/
def SectionDegree [Fintype ι] (x : P → Coord ι) (V : Set P) (n D : ℕ) : Prop :=
  ∃ f : Form (Fin n × ι), (∃ h : Coord (Fin n × ι), MvPolynomial.eval h f ≠ 0) ∧
    ∀ h : Coord (Fin n × ι), MvPolynomial.eval h f ≠ 0 →
      let S := {p ∈ V | ∀ i : Fin n, ∑ j : ι, h (i,j) * x p j = 0}
      S.Finite ∧ S.ncard = D

/-- All points are geometric. The coordinate bundle represents m times the
    polarization. Its top intersection is m^g times the normalized volume. -/
structure Model (P ι : Type) [AddCommGroup P] [Fintype ι] where
  x : P → Coord ι
  nz : ∀ p, x p ≠ 0
  faithful : ∀ p q, SamePoint (x p) (x q) → p = q
  image : ∀ z, z ≠ 0 → InClosure x Set.univ z → ∃ p, SamePoint z (x p)
  integral : IrreducibleIn x Set.univ
  add : RegularAddition x
  symmetric : ∃ T : Coord ι ≃ₗ[Qbar] Coord ι, ∀ p, SamePoint (T (x p)) (x (-p))
  m : ℕ
  g : ℕ
  vol : ℕ
  mpos : 0 < m
  vpos : 0 < vol
  degree : SectionDegree x Set.univ g (m ^ g * vol)

/-- Relative tuple height in the generated number field, divided by its degree. -/
def absoluteHeight [Fintype ι] (x : Coord ι) : ℝ :=
  let F := IntermediateField.adjoin ℚ (Set.range x)
  letI : NumberField F := {}
  let t : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  Height.logHeight t / (Module.finrank ℚ F : ℝ)

variable [AddCommGroup P] [Fintype ι]

def canonical (A : Model P ι) (p : P) : ℝ :=
  limUnder atTop (fun k : ℕ ↦
    absoluteHeight (A.x ((2 ^ k : ℕ) • p)) / ((4 : ℝ) ^ k * A.m))

def thresholds (A : Model P ι) (V : Set P) : Set ℝ :=
  {t | ∀ p ∈ V, InClosure A.x {q ∈ V | canonical A q ≤ t} (A.x p)}

def mu (A : Model P ι) (V : Set P) : ℝ := sInf (thresholds A V)

def Transverse (A : Model P ι) (V : Set P) : Prop :=
  ∀ (H : AddSubgroup P), ClosedIn A.x (H : Set P) → IrreducibleIn A.x (H : Set P) →
    ∀ a : P, (∀ p ∈ V, p - a ∈ H) → H = ⊤

structure Admissible (A : Model P ι) (V : Set P) (n d : ℕ) : Prop where
  closed : ClosedIn A.x V
  integral : IrreducibleIn A.x V
  transverse : Transverse A V
  positive : 0 < n
  proper : n < A.g
  dpos : 0 < d
  degree : SectionDegree A.x V n (A.m ^ n * d)

def root (r : ℕ) (x : ℝ) : ℝ := x ^ (1 / (r : ℝ))

def cost (g n : ℕ) : ℝ := ((g : ℝ) / n) ^ n
def eta (g n : ℕ) : ℝ := 1 / (3 * cost g n)
def Kzero (g n : ℕ) : ℝ :=
  root (g - n) (2 ^ g * cost g n ^ (g - n + 1))
def pairs (n : ℕ) : ℝ := Nat.choose (2 * n) 2

def coefficient (g n : ℕ) : ℝ :=
  eta g n ^ 4 / (24 * ((2 : ℝ) * n + 1) * (g : ℝ) ^ 6 * pairs n ^ 2 * Kzero g n)

def General : Prop :=
  ∀ {P ι : Type} [AddCommGroup P] [Fintype ι] (A : Model P ι), 2 ≤ A.g →
    ∀ (V : Set P) (n d : ℕ), Admissible A V n d →
      coefficient A.g n ≤ mu A V * root (A.g - n) ((d : ℝ) / A.vol)

def Target : Prop :=
  ∀ {P ι : Type} [AddCommGroup P] [Fintype ι] (A : Model P ι), 2 ≤ A.g →
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Set P) (n d : ℕ), Admissible A V n d →
      c ≤ mu A V * root (A.g - n) d

def Surface : Prop :=
  ∀ {P ι : Type} [AddCommGroup P] [Fintype ι] (A : Model P ι), A.g = 2 →
    ∀ (V : Set P) (d : ℕ), Admissible A V 1 d →
      (A.vol : ℝ) / 95551488 ≤ mu A V * d

def cubic (a b : ℚ) (z : Coord (Fin 3)) : Prop :=
  z 1 ^ 2 * z 2 = z 0 ^ 3 + (a : Qbar) * z 0 * z 2 ^ 2 + (b : Qbar) * z 2 ^ 3

/-- Segre of a short Weierstrass plane cubic with itself. -/
structure EllipticProduct {E : Type} [AddCommGroup E]
    (A : Model (E × E) (Fin 3 × Fin 3)) : Prop where
  dim : A.g = 2
  scale : A.m = 3
  volume : A.vol = 2
  presentation : ∃ (a b : ℚ) (z : E → Coord (Fin 3)),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ (∀ p, z p ≠ 0 ∧ cubic a b (z p)) ∧
    (∀ w, w ≠ 0 → cubic a b w → ∃ p, SamePoint w (z p)) ∧
    (z 0) 0 = 0 ∧ (z 0) 2 = 0 ∧
    ∀ p q, SamePoint (A.x (p,q)) (segre (z p) (z q))

def EllipticSquare : Prop :=
  ∀ {E : Type} [AddCommGroup E] (A : Model (E × E) (Fin 3 × Fin 3)),
    EllipticProduct A → ∀ (V : Set (E × E)) (d : ℕ), Admissible A V 1 d →
      (1 : ℝ) / 47775744 ≤ mu A V * d

end Research
end
