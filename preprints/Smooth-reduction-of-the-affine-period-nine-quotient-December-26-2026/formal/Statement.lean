import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic.Ring

/- The two indeterminates live in different polynomial rings.
   The parameter is the inner X, and the marked point is the outer X. -/
open Polynomial
open scoped TensorProduct

noncomputable section
namespace D06

abbrev Parameter := Polynomial ℤ
abbrev Plane := Polynomial Parameter

def c : Plane := C (X : Parameter)

def x : ℕ → Plane
  | 0 => X
  | n + 1 => (x n) ^ 2 + c

def f : Plane := x 1
def F : Plane := x 3 - X
def G : Plane := x 9 - X

def U : Plane := (x 0 + x 3) * (x 1 + x 4) * (x 2 + x 5)
def V : Plane := (x 3 + x 6) * (x 4 + x 7) * (x 5 + x 8)
def H : Plane := 1 + U + U * V

/-- All representatives with equal classes before and after substitution,
    mapped into the quotient. The descent clause below makes this precisely
    the fixed subring of the induced endomorphism. -/
def invariants : Subring (AdjoinRoot H) :=
  let q := AdjoinRoot.mk H
  (q.eqLocus (q.comp (Polynomial.compRingHom f))).map q

/-- Polynomial identifications that must also be proved. -/
def Model : Prop :=
  F ≠ 0 ∧ G = F * H ∧ H ∣ H.comp f

/-- The order of operations is part of the target. -/
def SmoothAt (p : ℕ) : Prop :=
  Algebra.Smooth (ZMod p) (ZMod p ⊗[ℤ] ↥invariants)

/-- No assumptions on smoothness, the list of bad parameters or the computations. -/
def AffineSmooth : Prop :=
  Model ∧ SmoothAt 3 ∧ SmoothAt 7 ∧ SmoothAt 19 ∧ SmoothAt 73

end D06
end

