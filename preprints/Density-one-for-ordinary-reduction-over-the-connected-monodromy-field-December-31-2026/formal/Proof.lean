/- Descent -/
section
open Filter
open scoped Topology
noncomputable section
namespace OrdinaryReduction

/-! Weighted windows along a sequence of centers, indexed by a scale divisor.
The place type only contains the retained degree-one places. -/
universe u

structure Windows (V : Type u) where
  band : ℕ → ℕ → Finset V
  weight : V → ℝ
  nonneg : 0 ≤ weight

namespace Windows
variable {V : Type u} (W : Windows V)

def mass (d : ℕ) (S : Set V) (n : ℕ) : ℝ :=
  ∑ v ∈ W.band d n, S.indicator W.weight v

def rare (d : ℕ) (S : Set V) : Prop :=
  Tendsto (W.mass d S) atTop (𝓝 0)

def rich (d : ℕ) (S : Set V) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ W.mass d S n

variable {d : ℕ} {S T : Set V}

theorem mass_nonneg (d : ℕ) (S : Set V) : 0 ≤ W.mass d S :=
  fun _ => Finset.sum_nonneg fun v _ => Set.indicator_nonneg (fun a _ => W.nonneg a) v

theorem mass_mono (d : ℕ) (h : S ⊆ T) : W.mass d S ≤ W.mass d T :=
  fun _ => Finset.sum_le_sum fun v _ => Set.indicator_le_indicator_of_subset h W.nonneg v

theorem rare_mono (h : S ⊆ T) (ht : W.rare d T) : W.rare d S :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (W.mass_nonneg d S) (W.mass_mono d h)

theorem rich_mono (h : S ⊆ T) (hs : W.rich d S) : W.rich d T :=
  let ⟨c, hc, hcs⟩ := hs
  ⟨c, hc, hcs.mono fun n hn => hn.trans (W.mass_mono d h n)⟩

end Windows

namespace Windows
variable {V : Type u} (W : Windows V) {d : ℕ} {S : Set V}

/-- A different witness may work for each place. The set of possible witnesses is fixed. -/
theorem rare_cover {ι : Type} (I : Finset ι) (T : ι → Set V)
    (ht : ∀ i ∈ I, W.rare d (T i))
    (cover : ∀ v ∈ S, ∃ i ∈ I, v ∈ T i) : W.rare d S :=
  have pointwise (v : V) :
      S.indicator W.weight v ≤ ∑ i ∈ I, (T i).indicator W.weight v :=
    have hn (i : ι) (_ : i ∈ I) : 0 ≤ (T i).indicator W.weight v :=
      Set.indicator_nonneg (fun a _ => W.nonneg a) v
    Classical.byCases
      (fun hv : v ∈ S =>
        let ⟨i, hi, hvi⟩ := cover v hv
        calc
          _ = W.weight v := Set.indicator_of_mem hv _
          _ = (T i).indicator W.weight v := (Set.indicator_of_mem hvi _).symm
          _ ≤ _ := Finset.single_le_sum hn hi)
      (fun hv => (Set.indicator_of_notMem hv W.weight).trans_le (Finset.sum_nonneg hn))
  have small := tendsto_finsetSum (f := fun i => W.mass d (T i)) (a := fun _ => (0 : ℝ)) I ht
  have limit : Tendsto (fun n => ∑ i ∈ I, W.mass d (T i) n) atTop (𝓝 0) := by
    simpa using small
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limit (W.mass_nonneg _ _)
    fun n => (Finset.sum_le_sum (s := W.band d n) (fun v _ => pointwise v)).trans_eq
      Finset.sum_comm

end Windows

namespace Windows
variable {V : Type u} (W : Windows V) {d : ℕ} {S : Set V}

theorem mass_compl (d : ℕ) (S : Set V) (n : ℕ) :
    W.mass d Sᶜ n = W.mass d Set.univ n - W.mass d S n := by
  simp [mass, Set.indicator_compl, Finset.sum_sub_distrib]

theorem rich_compl (total : W.rich d Set.univ) (hs : W.rare d S) :
    W.rich d Sᶜ :=
  let ⟨c, hc, ev⟩ := total
  ⟨c / 2, half_pos hc, (ev.and (Tendsto.eventually_lt_const (half_pos hc) hs)).mono
    fun n hn => (le_sub_iff_add_le.mpr
      ((add_le_add_right hn.2.le (c/2)).trans ((add_halves c).trans_le hn.1))).trans_eq
        (W.mass_compl d S n).symm⟩

theorem not_rich_empty (d : ℕ) : ¬ W.rich d ∅ :=
  fun ⟨_, hc, ev⟩ =>
    let ⟨n, hn⟩ := ev.exists
    have hz : W.mass d ∅ n = 0 := by simp [mass]
    (not_lt_of_ge (hn.trans_eq hz)) hc

end Windows

/-- The numerators are the elementary symmetric functions in the powers of
the Frobenius roots, before division by the residue characteristic. -/
structure TraceData (V : Type u) where
  prime : V → ℕ
  rank : V → ℕ
  numerator : ℕ → ℕ → V → ℤ

namespace TraceData

variable {V : Type u} (A : TraceData V)

def integral (h k : ℕ) : Set V :=
  {v | (A.prime v : ℤ) ^ k ∣ A.numerator h k v}

def below (i : ℕ) : Set V := {v | A.rank v < i}

/-- Only the nonintegrality conclusions of §2 are needed here. -/
structure Tests (g B : ℕ) : Prop where
  bound (v : V) : A.rank v ≤ g
  low (v : V) (h : ℕ) : A.rank v < h → h ≤ g → v ∈ A.integral h 1
  unit (v : V) (k : ℕ) : 0 < A.rank v → 0 < k → v ∉ A.integral (A.rank v) k
  pair (v : V) (k : ℕ) : A.rank v + 1 = g → 2 ≤ k → 2 ∣ k → v ∉ A.integral g k
  newton (v : V) : A.rank v + 1 < g →
    ∃ k, 2 ≤ k ∧ k ≤ B ∧ v ∉ A.integral (A.rank v + 1) k

/-- D₀ in §3.2. The parameter q can be any common multiple of the needed powers. -/
def cap (g q : ℕ) : ℕ := 2 * q ^ (g - 1)

/-- The special initial stage permits only d = 1. -/
def allowed (g q i d : ℕ) : Prop :=
  if i = g then d = 1 else 2 * q ^ (g - 1 - i) ∣ d ∧ d ∣ cap g q

/-- Sequence specialization of Proposition 3.1. The input and output bands
are related by the exact equality of their centers after dilation by k. -/
def Comparison (W : Windows V) (g D : ℕ) : Prop :=
  ∀ b k h : ℕ, 0 < b → 2 ≤ k → b * k ≤ D → 1 ≤ h → h ≤ g →
    W.rich b (A.integral h 1) → W.rare (b * k) (A.integral h k)ᶜ

variable {g B q i d : ℕ}

theorem allowed_lower (hi : i < g) (hd : allowed g q i d) :
    2 * q ^ (g - 1 - i) ∣ d ∧ d ∣ cap g q :=
  by simpa [allowed, hi.ne] using hd


theorem allowed_previous {k : ℕ} (hi : i + 1 < g) (hd : allowed g q i d)
    (hk : k ∣ q) : k ∣ d ∧ allowed g q (i + 1) (d / k) :=
  have hd' := allowed_lower (Nat.lt_of_succ_lt hi) hd
  have he : g - 1 - i = (g - 1 - (i + 1)) + 1 := by omega
  have heq : 2 * q ^ (g - 1 - i) = q * (2 * q ^ (g - 1 - (i + 1))) :=
    calc
      _ = 2 * (q * q ^ (g - 1 - (i + 1))) :=
        congrArg (fun t => 2 * t) ((congrArg (q ^ ·) he).trans Nat.pow_succ')
      _ = _ := Nat.mul_left_comm _ _ _
  have hdiv : k * (2 * q ^ (g - 1 - (i + 1))) ∣ d :=
    Nat.dvd_trans (Nat.mul_dvd_mul_right hk _) (heq ▸ hd'.1)
  have kd : k ∣ d := Nat.dvd_trans (Nat.dvd_mul_right _ _) hdiv
  have ha : 2 * q ^ (g - 1 - (i + 1)) ∣ d / k ∧ d / k ∣ cap g q :=
    ⟨Nat.dvd_div_of_mul_dvd hdiv, Nat.dvd_trans (Nat.div_dvd_of_dvd kd) hd'.2⟩
  ⟨kd, by simpa [allowed, hi.ne] using ha⟩


/-- Admissible exterior degree and exponent for one step from i+1 down to i. -/
def usable (g q i d : ℕ) (p : ℕ × ℕ) : Prop :=
  i + 1 ≤ p.1 ∧ p.1 ≤ g ∧ 2 ≤ p.2 ∧ p.2 ∣ d ∧ allowed g q (i+1) (d / p.2)

/-- A bad rank at the smaller primes is detected by some admissible pair.
The pair is allowed to depend on the place. -/
theorem witness (ht : A.Tests g B) (hB : 2 ≤ B) (hq : 0 < q)
    (mult : ∀ k, 2 ≤ k → k ≤ B → k ∣ q)
    (hi : i < g) (hd : allowed g q i d) (v : V) (hv : i ≤ A.rank v) :
    ∃ p, usable g q i d p ∧ v ∉ A.integral p.1 p.2 :=
  have bound := ht.bound v
  have divs := allowed_lower hi hd
  have dp := Nat.pos_of_dvd_of_pos divs.2 (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos hq))
  have even : 2 ∣ d := Nat.dvd_trans (Nat.dvd_mul_right _ _) divs.1
  have two := Nat.le_of_dvd dp even
  if e : i + 1 = g then
    have old : allowed g q (i+1) (d/d) := by simp [allowed, e, Nat.div_self dp]
    have detect : v ∉ A.integral g d :=
      if top : A.rank v = g then
        top ▸ ht.unit v d (by omega) dp
      else ht.pair v d (by omega) two even
    ⟨(g,d), ⟨e.le, Nat.le_refl _, two, Nat.dvd_refl d, old⟩, detect⟩
  else
    have lower : i + 1 < g := Nat.lt_of_le_of_ne hi e
    if r : A.rank v = i then
      let ⟨k, k2, kB, bad⟩ := ht.newton v (r ▸ lower)
      have good := allowed_previous lower hd (mult k k2 kB)
      ⟨(A.rank v + 1,k), ⟨Nat.succ_le_succ hv, by omega, k2, good⟩, bad⟩
    else
      have good := allowed_previous lower hd (mult 2 (Nat.le_refl _) hB)
      ⟨(A.rank v,2), ⟨Nat.lt_of_le_of_ne hv (Ne.symm r), bound, Nat.le_refl _, good⟩,
        ht.unit v 2 (by omega) (by decide)⟩


/-- Once every relevant preceding scale is rich, the union of possible failures
at this scale is rare. No conditional independence of the tests is needed. -/
theorem descent_step (W : Windows V) (ht : A.Tests g B) (hB : 2 ≤ B) (hq : 0 < q)
    (mult : ∀ k, 2 ≤ k → k ≤ B → k ∣ q)
    (compare : A.Comparison W g (cap g q))
    (hi : i < g) (hd : allowed g q i d)
    (prev : ∀ b, allowed g q (i+1) b → W.rich b (A.below (i+1))) :
    W.rare d (A.below i)ᶜ :=
  open Classical in
  let I := ((Finset.range (g+1)) ×ˢ (Finset.range (d+1))).filter (usable g q i d)
  let T (p : ℕ × ℕ) := (A.integral p.1 p.2)ᶜ
  have dc := (allowed_lower hi hd).2
  have cap_pos : 0 < cap g q := Nat.mul_pos (by decide) (Nat.pow_pos hq)
  have dp := Nat.pos_of_dvd_of_pos dc cap_pos
  have small (p : ℕ × ℕ) (hp : p ∈ I) : W.rare d (T p) :=
    let ⟨ih, hg, k2, kd, old⟩ := (Finset.mem_filter.mp hp).2
    have pb := Nat.div_pos (Nat.le_of_dvd dp kd) (Nat.lt_of_lt_of_le (by decide) k2)
    have sub : A.below (i+1) ⊆ A.integral p.1 1 :=
      fun v hv => ht.low v _ (Nat.lt_of_lt_of_le hv ih) hg
    have rich := W.rich_mono sub (prev (d / p.2) old)
    have eqWitness := Nat.div_mul_cancel kd
    have le := Nat.le_of_dvd cap_pos dc
    have used := compare (d / p.2) p.2 p.1 pb k2 (eqWitness.trans_le le)
      (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) ih) hg rich
    Eq.mp (congrArg (fun t => W.rare t (T p)) eqWitness) used
  have cover (v : V) (hv : v ∈ (A.below i)ᶜ) : ∃ p ∈ I, v ∈ T p :=
    let ⟨p, ok, bad⟩ := A.witness ht hB hq mult hi hd v (Nat.le_of_not_lt hv)
    have hg := ok.2.1
    have kd := ok.2.2.2.1
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hg),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd dp kd))⟩, ok⟩, bad⟩
  W.rare_cover I T small cover


/-- Section 3.2. The initial positive mass of nonordinary places is impossible,
even along one exceptional subsequence. Only the finitely many indicated
smaller windows require a lower bound for their total mass. -/
theorem descent (W : Windows V) (ht : A.Tests g B) (hg : 0 < g) (hB : 2 ≤ B)
    (hq : 0 < q) (mult : ∀ k, 2 ≤ k → k ≤ B → k ∣ q)
    (total : ∀ d, d ∣ cap g q → W.rich d Set.univ)
    (compare : A.Comparison W g (cap g q)) :
    ¬ W.rich 1 (A.below g) :=
  fun first =>
  let P (j : ℕ) := ∀ d, allowed g q j d → W.rich d (A.below j)
  have base : P g :=
    fun d hd =>
      have eqWitness : d = 1 := by simpa [allowed] using hd
      eqWitness.symm ▸ first
  have step (i : ℕ) (hi : i < g) (prev : P (i+1)) : P i :=
    fun d hd =>
      have tiny := A.descent_step W ht hB hq mult compare hi hd prev
      have rich := W.rich_compl (total d (allowed_lower hi hd).2) tiny
      show W.rich d (A.below i) from (compl_compl (A.below i)) ▸ rich
  have last : P 0 :=
    Nat.decreasingInduction (motive := fun i _ => P i) step base (Nat.zero_le g)
  have allowed_last : allowed g q 0 (cap g q) := by
    simp [allowed, cap, hg.ne]
  have empty : A.below 0 = ∅ := by simp [below]
  W.not_rich_empty (cap g q) (empty ▸ last (cap g q) allowed_last)

end TraceData

end OrdinaryReduction
end
end

/- LocalRoots -/
section
noncomputable section
namespace OrdinaryReduction.TraceData
variable {V : Type} (A : TraceData V) {g B : ℕ}

/-- Frobenius roots reduced in a common residue field, with multiplicity.
The support-cardinality identity is the geometric unit-root input of §2.1. -/
structure Reduction (g : ℕ) (v : V) where
  κ : Type
  [field : Field κ]
  [charP : CharP κ (A.prime v)]
  root : Fin (2*g) → κ
  units : Finset (Fin (2*g))
  support (j : Fin (2*g)) : j ∈ units ↔ root j ≠ 0
  card : units.card = A.rank v
  coefficient (h k : ℕ) : 1 ≤ h → h ≤ g → 1 ≤ k →
    (A.numerator h k v : κ) =
      ∑ I ∈ Finset.univ.powersetCard h, ∏ j ∈ I, root j ^ k

attribute [local instance] Reduction.field Reduction.charP

namespace Reduction
variable {A} {v : V} (R : A.Reduction g v)

theorem vanishes {I : Finset (Fin (2*g))} (miss : ¬ I ⊆ R.units) {k : ℕ} (hk : 0 < k) :
    (∏ j ∈ I, R.root j ^ k) = 0 :=
  let ⟨j, hj, hj'⟩ := Finset.not_subset.mp miss
  have zero : R.root j = 0 := Classical.byContradiction fun h => hj' ((R.support j).mpr h)
  Finset.prod_eq_zero hj ((congrArg (· ^ k) zero).trans (zero_pow hk.ne'))

include R in
theorem low {h : ℕ} (gt : A.rank v < h) (le : h ≤ g) : v ∈ A.integral h 1 :=
  have hz : (A.numerator h 1 v : R.κ) = 0 :=
    (R.coefficient h 1 (Nat.lt_of_le_of_lt (Nat.zero_le _) gt) le (le_refl _)).trans
      (Finset.sum_eq_zero fun _ hI =>
        have card := (Finset.mem_powersetCard.mp hI).2
        R.vanishes (fun sub =>
          (not_le_of_gt gt) (card.symm.trans_le ((Finset.card_le_card sub).trans_eq R.card))) one_pos)
  show (A.prime v : ℤ)^1 ∣ A.numerator h 1 v from
    (pow_one (A.prime v : ℤ)).symm ▸ (CharP.intCast_eq_zero_iff R.κ _ _).mp hz

include R in
theorem unique_product (pos : 0 < A.rank v) (le : A.rank v ≤ g) {k : ℕ} (hk : 0 < k) :
    ¬ (A.prime v : ℤ) ∣ A.numerator (A.rank v) k v :=
  have member : R.units ∈ Finset.univ.powersetCard (A.rank v) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, R.card⟩
  have eqWitness : (A.numerator (A.rank v) k v : R.κ) = ∏ j ∈ R.units, R.root j ^ k :=
    (R.coefficient _ _ pos le hk).trans
      (Finset.sum_eq_single R.units
        (fun _ hv ne => R.vanishes (fun sub =>
          ne (Finset.eq_of_subset_of_card_le sub
            (R.card.trans (Finset.mem_powersetCard.mp hv).2.symm).le)) hk)
        (fun hn => (hn member).elim))
  have nz : (∏ j ∈ R.units, R.root j ^ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero k ((R.support j).mp hj)
  fun dvd => nz (eqWitness.symm.trans ((CharP.intCast_eq_zero_iff R.κ _ _).mpr dvd))

include R in
theorem unit (pos : 0 < A.rank v) (le : A.rank v ≤ g) {k : ℕ} (hk : 0 < k) :
    v ∉ A.integral (A.rank v) k :=
  fun dvd => R.unique_product pos le hk (dvd_trans (dvd_pow_self _ hk.ne') dvd)

end Reduction

/-- Two local arguments remain beyond root reduction. They concern the
intermediate slopes, including possible cancellation at lower ranks. -/
structure LocalInput (g B : ℕ) where
  roots (v : V) : A.Reduction g v
  bound (v : V) : A.rank v ≤ g
  pair (v : V) (k : ℕ) : A.rank v + 1 = g → 2 ≤ k → 2 ∣ k → v ∉ A.integral g k
  newton (v : V) : A.rank v + 1 < g →
    ∃ k, 2 ≤ k ∧ k ≤ B ∧ v ∉ A.integral (A.rank v + 1) k

theorem LocalInput.tests {A : TraceData V} (L : A.LocalInput g B) : A.Tests g B where
  bound := L.bound
  low v _ := (L.roots v).low
  unit v _ hp := (L.roots v).unit hp (L.bound v)
  pair := L.pair
  newton := L.newton

end OrdinaryReduction.TraceData
end
end

/- PrimeWindows -/
section
open Filter
open scoped Topology
noncomputable section
namespace OrdinaryReduction
universe u

/-- Retained degree-one places. The norm is thus the underlying rational prime.
The discarded places will be estimated separately. -/
structure PrimeData (V : Type u) extends TraceData V where
  isPrime (v : V) : (prime v).Prime
  finite (X : ℝ) : {v | (prime v : ℝ) ≤ X}.Finite
  degree : ℕ
  degPos : 0 < degree

namespace PrimeData
open Real
variable {V : Type u} (P : PrimeData V)

def weight (v : V) : ℝ :=
  log (P.prime v) / (P.prime v : ℝ) / P.degree

theorem weight_nonneg : 0 ≤ P.weight :=
  fun v => div_nonneg
    (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (P.isPrime v).one_lt.le))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

open Classical in
def band (r t : ℝ) : Finset V :=
  (P.finite (exp (t + r))).toFinset.filter fun v => |log (P.prime v) - t| < r

/-- Formula (3.1), with one summand per retained place and no normality assumption. -/
def mass (r : ℝ) (S : Set V) (t : ℝ) : ℝ :=
  ∑ v ∈ P.band r t, S.indicator P.weight v

def windows (r : ℝ) (T : ℕ → ℝ) : Windows V where
  weight := P.weight
  nonneg := P.weight_nonneg
  band d n := P.band r (T n / d)

/-- Logarithmic interval consequence (3.2) of the prime ideal theorem. -/
def Total : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (P.mass r Set.univ) atTop (𝓝 (2 * r / P.degree))

/-- The arithmetic conclusion of Proposition 3.1, with all sequences of centers. -/
def Transfer (g : ℕ) : Prop :=
  ∀ (h k : ℕ), 1 ≤ h → h ≤ g → 2 ≤ k →
    ∀ r : ℝ, 0 < r → r ≤ 1 / (100 * (k : ℝ)) →
      ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ P.mass r (P.integral h 1) (k * T n)) →
        Tendsto (fun n => P.mass r (P.integral h k)ᶜ (T n)) atTop (𝓝 0)

variable {r : ℝ} {g D : ℕ} {T : ℕ → ℝ}



theorem comparison (comp : P.Transfer g) (ht : Tendsto T atTop atTop)
    (hr : 0 < r) (width : r ≤ 1 / (100 * D)) :
    P.toTraceData.Comparison (P.windows r T) g D :=
  fun b k h hb hk hbkd hh hle parent =>
    have kp : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
    have pos : 0 < b * k := Nat.mul_pos hb kp
    have kD : k ≤ D := Nat.le_trans (Nat.le_of_dvd pos (Nat.dvd_mul_left k b)) hbkd
    have mk : 0 < 100 * (k : ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr kp)
    have width' := width.trans (one_div_le_one_div_of_le mk
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kD) (by positivity)))
    let U (n : ℕ) := T n / ((b * k : ℕ) : ℝ)
    have large : Tendsto U atTop atTop := ht.atTop_div_const (Nat.cast_pos.mpr pos)
    have eqWitness (n : ℕ) : k * U n = T n / b := by
      simp [U, Nat.cast_mul, div_mul_eq_div_div, mul_div_cancel₀ _ (show (k : ℝ) ≠ 0 from (Nat.cast_pos.mpr kp).ne')]
    let ⟨c, hc, ev⟩ := parent
    comp h k hh hle hk r hr width' U large
      ⟨c, hc, ev.mono fun n hn => (congrArg (P.mass r (P.integral h 1)) (eqWitness n)).symm ▸ hn⟩

theorem rich_univ (total : P.Total) (ht : Tendsto T atTop atTop)
    (hr : 0 < r) (pos : 0 < D) (d : ℕ) (hd : d ∣ D) :
    (P.windows r T).rich d Set.univ :=
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd pos)
  have lim := (total r hr).comp (ht.atTop_div_const dp)
  have val : 0 < 2 * r / (P.degree : ℝ) :=
    div_pos (mul_pos (by positivity) hr) (Nat.cast_pos.mpr P.degPos)
  ⟨_, half_pos val, (lim.eventually_const_lt (half_lt_self val)).mono fun _ h => h.le⟩


theorem mass_nonneg (r : ℝ) (S : Set V) (t : ℝ) : 0 ≤ P.mass r S t :=
  Finset.sum_nonneg fun v _ => Set.indicator_nonneg (fun a _ => P.weight_nonneg a) v

/-- No sequence extraction hypothesis. A failure at arbitrarily late real
centers itself supplies the sequence to which the comparison applies. -/
theorem vanishing {B q : ℕ} (htest : P.Tests g B) (hg : 0 < g) (hB : 2 ≤ B)
    (hq : 0 < q) (mult : ∀ k, 2 ≤ k → k ≤ B → k ∣ q)
    (total : P.Total) (comp : P.Transfer g)
    (hr : 0 < r) (width : r ≤ 1 / (100 * (TraceData.cap g q : ℝ))) :
    Tendsto (P.mass r (P.below g)) atTop (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun t =>
    ha.trans_le (P.mass_nonneg _ _ t), fun c hc => Classical.byContradiction fun fail =>
    have late := frequently_atTop.mp (not_eventually.mp fail)
    let T (n : ℕ) := (late n).choose
    have large : Tendsto T atTop atTop :=
      tendsto_atTop_mono (fun n => (late n).choose_spec.1) tendsto_natCast_atTop_atTop
    have rich : (P.windows r T).rich 1 (P.below g) :=
      ⟨c, hc, Eventually.of_forall fun n =>
        have center : T n / (↑(1 : ℕ) : ℝ) = T n := by simp
        have bad : c ≤ P.mass r (P.below g) (T n) := le_of_not_gt (late n).choose_spec.2
        show c ≤ P.mass r (P.below g) (T n / (↑(1 : ℕ) : ℝ)) from center.symm ▸ bad⟩
    have pos : 0 < TraceData.cap g q := Nat.mul_pos (by decide) (Nat.pow_pos hq)
    P.toTraceData.descent _ htest hg hB hq mult
      (P.rich_univ total large hr pos) (P.comparison comp large hr width) rich⟩

end PrimeData

end OrdinaryReduction
end
end

/- Cutoffs -/
section
open Filter
open scoped Topology
noncomputable section
namespace OrdinaryReduction
universe u
namespace PrimeData
open Real
variable {V : Type u} (P : PrimeData V) {r : ℝ}


/-- Eventual bounds on a function contract when the earlier interval
contributes a fixed fraction and the last part costs a vanishing error. -/
theorem squeeze_decay {f e : ℝ → ℝ} {a r : ℝ}
    (nonneg : ∀ᶠ t in atTop, 0 ≤ f t)
    (bound : ∀ᶠ t in atTop, f t ≤ 2)
    (ha : 0 ≤ a) (hlt : a < 1)
    (err : Tendsto e atTop (𝓝 0))
    (step : ∀ᶠ t in atTop, f t ≤ a * f (t - r) + e t) :
    Tendsto f atTop (𝓝 0) :=
  let ⟨b, ab, b1⟩ := exists_between hlt
  have bp := ha.trans_lt ab
  have shift : Tendsto (fun t : ℝ => t - r) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-r) tendsto_id
  have decay (j : ℕ) : ∀ᶠ t in atTop, f t ≤ b ^ j * 2 :=
    Nat.rec (motive := fun i => ∀ᶠ t in atTop, f t ≤ b ^ i * 2)
      (by simpa using bound)
      (fun i ih =>
        have ep : 0 < (b-a) * (b^i * 2) :=
          mul_pos (sub_pos.mpr ab) (mul_pos (pow_pos bp i) (by positivity))
        (step.and ((shift.eventually ih).and (err.eventually_lt_const ep))).mono fun t ht =>
          calc
            _ ≤ a * f (t - r) + e t := ht.1
            _ ≤ a * (b ^ i * 2) + (b-a) * (b^i * 2) :=
              add_le_add (mul_le_mul_of_nonneg_left ht.2.1 ha) ht.2.2.le
            _ = b ^ (i+1) * 2 := by ring) j
  have lim : Tendsto (fun i : ℕ => b^i * 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one bp.le b1).mul_const (2 : ℝ)
  tendsto_order.mpr ⟨fun _ h => nonneg.mono fun _ hn => h.trans_le hn,
    fun _ h => let ⟨i, hi⟩ := (lim.eventually_lt_const h).exists
               (decay i).mono fun _ hb => hb.trans_lt hi⟩


open Classical in
def upto (S : Set V) (x : ℝ) : Finset V :=
  (P.finite x).toFinset.filter (· ∈ S)

theorem mem_upto {x : ℝ} {S : Set V} {v : V} :
    v ∈ P.upto S x ↔ (P.prime v : ℝ) ≤ x ∧ v ∈ S := by
  simp [upto]

theorem upto_mono {x y : ℝ} {S U : Set V} (hs : S ⊆ U) (hxy : x ≤ y) :
    P.upto S x ⊆ P.upto U y :=
  fun _ hv => P.mem_upto.mpr
    ⟨(P.mem_upto.mp hv).1.trans hxy, hs (P.mem_upto.mp hv).2⟩

def scaled (S : Set V) (t : ℝ) : ℝ :=
  (P.upto S (exp t)).card * (t / exp t)

theorem scaled_nonneg (S : Set V) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.scaled S t :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht (exp_pos _).le)

variable {S : Set V} {v : V} {t : ℝ}

theorem slice_mem (hr : 0 < r) (hv : v ∈ P.upto S (exp t))
    (old : v ∉ P.upto S (exp (t-r))) :
    v ∈ P.band r t ∧ t-r < log (P.prime v) :=
  have pp : 0 < (P.prime v : ℝ) := Nat.cast_pos.mpr (P.isPrime v).pos
  have ⟨upper, inside⟩ := P.mem_upto.mp hv
  have lb : exp (t-r) < P.prime v :=
    lt_of_not_ge fun h => old (P.mem_upto.mpr ⟨h, inside⟩)
  have lower := (lt_log_iff_exp_lt pp).mpr lb
  have lt : log (P.prime v) ≤ t := (log_le_log pp upper).trans_eq (log_exp _)
  have high := upper.trans (exp_le_exp.mpr (le_add_of_nonneg_right hr.le))
  ⟨Finset.mem_filter.mpr ⟨(P.finite _).mem_toFinset.mpr high,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩, lower⟩


theorem slice_weight (hr : 0 < r) (ht : 2*r < t)
    (hv : v ∈ P.upto S (exp t)) (old : v ∉ P.upto S (exp (t-r))) :
    t / exp t ≤ (2 * P.degree) * S.indicator P.weight v :=
  have pp : 0 < (P.prime v : ℝ) := Nat.cast_pos.mpr (P.isPrime v).pos
  have pm : 0 < (P.degree : ℝ) := Nat.cast_pos.mpr P.degPos
  have upper := (P.mem_upto.mp hv).1
  have lower := (P.slice_mem hr hv old).2
  have cut : t ≤ 2 * log (P.prime v) := by linarith
  calc
    _ ≤ t / (P.prime v : ℝ) := div_le_div_of_nonneg_left (by linarith) pp upper
    _ ≤ (2 * log (P.prime v)) / (P.prime v : ℝ) :=
      div_le_div_of_nonneg_right cut pp.le
    _ = _ := by
      simp [Set.indicator_of_mem (P.mem_upto.mp hv).2, weight, mul_assoc,
        mul_div_cancel₀ _ pm.ne', mul_div_assoc]


open Classical in
theorem scaled_step (S : Set V) (hr : 0 < r) (ht : 2*r < t) :
    P.scaled S t ≤ P.scaled S (t-r) * (exp (-r) * (t / (t-r))) +
      2 * P.degree * P.mass r S t :=
  let X := P.upto S (exp t)
  let Y := P.upto S (exp (t-r))
  let Z := X \ Y
  have sub : Y ⊆ X := P.upto_mono (Set.Subset.refl S) (exp_le_exp.mpr (sub_le_self t hr.le))
  have card : (X.card : ℝ) = Y.card + (Z.card : ℝ) :=
    (congrArg (Nat.cast : ℕ → ℝ) (Finset.card_sdiff_add_card_eq_card sub).symm).trans
      ((Nat.cast_add _ _).trans (add_comm _ _))
  have last : Z ⊆ P.band r t := fun v hv =>
    (P.slice_mem hr (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2).1
  have high : Z.card * (t / exp t) ≤ 2 * P.degree * P.mass r S t :=
    calc
      _ = ∑ _v ∈ Z, t / exp t := by simp
      _ ≤ ∑ v ∈ Z, (2 * P.degree) * S.indicator P.weight v :=
        Finset.sum_le_sum fun v hv =>
          P.slice_weight hr ht (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2
      _ ≤ ∑ v ∈ P.band r t, (2 * P.degree) * S.indicator P.weight v :=
        Finset.sum_le_sum_of_subset_of_nonneg last fun v _ _ =>
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun a _ => P.weight_nonneg a) v)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have tp : 0 < t-r := by linarith
  have old : (Y.card : ℝ) * (t / exp t) =
      P.scaled S (t-r) * (exp (-r) * (t / (t-r))) := by
    simp [scaled, Y, exp_sub, exp_neg, div_eq_mul_inv, mul_comm, mul_assoc,
      mul_left_comm, tp.ne']
  calc
    _ = (Y.card + (Z.card : ℝ)) * (t / exp t) := congrArg (· * (t / exp t)) card
    _ = _ := add_mul _ _ _
    _ ≤ _ := add_le_add old.le high



theorem scale_ratio_limit (r : ℝ) :
    Tendsto (fun t : ℝ => exp (-r) * (t / (t-r))) atTop (𝓝 (exp (-r))) :=
  have shift : Tendsto (fun t : ℝ => t - r) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-r) tendsto_id
  have lim : Tendsto (fun t : ℝ => 1 + r / (t-r)) atTop (𝓝 1) := by
    simpa using (shift.const_div_atTop r).const_add 1
  have quotient : Tendsto (fun t : ℝ => t / (t-r)) atTop (𝓝 1) :=
    lim.congr' ((eventually_gt_atTop r).mono fun t ht =>
      calc
        _ = (t-r)/(t-r) + r/(t-r) := congrArg (· + r/(t-r)) (div_self (sub_pos.mpr ht).ne').symm
        _ = t/(t-r) := (add_div _ _ _).symm.trans (congrArg (· / (t-r)) (sub_add_cancel t r)))
  by simpa using quotient.const_mul (exp (-r))

/-- The retained degree-one part of the prime ideal theorem, parametrized by log x. -/
def PrimeCount : Prop :=
  Tendsto (P.scaled Set.univ) atTop (𝓝 1)

/-- A fixed positive radius suffices to control every large cutoff. -/
theorem of_windows (hr : 0 < r) (pit : P.PrimeCount)
    (tiny : Tendsto (P.mass r S) atTop (𝓝 0)) :
    Tendsto (P.scaled S) atTop (𝓝 0) :=
  have bound : ∀ᶠ t in atTop, P.scaled S t ≤ 2 :=
    ((eventually_ge_atTop (0 : ℝ)).and
      (Tendsto.eventually_lt_const (show (1 : ℝ) < 2 from one_lt_two) pit)).mono fun t ht =>
      le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (P.upto_mono (Set.subset_univ S) (le_refl (exp t)))))
        (div_nonneg ht.1 (exp_pos t).le)) ht.2.le
  let ⟨a, lower, upper⟩ := exists_between (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have err : Tendsto (fun t => 2 * P.degree * P.mass r S t) atTop (𝓝 0) := by
    simpa using tiny.const_mul (2 * (P.degree : ℝ))
  have shrink := (scale_ratio_limit r).eventually_lt_const lower
  squeeze_decay (r := r)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => P.scaled_nonneg S ht)
    bound ((exp_pos _).le.trans lower.le) upper err
    (((eventually_gt_atTop (2*r)).and shrink).mono fun t ht =>
      have pos : 0 ≤ t-r := by linarith [ht.1]
      (P.scaled_step S hr ht.1).trans
        (add_le_add_left ((mul_le_mul_of_nonneg_left ht.2.le
          (P.scaled_nonneg S pos)).trans_eq (mul_comm _ _)) _))

end PrimeData

end OrdinaryReduction
end
end

/- Density -/
section
open Filter
open scoped Topology
noncomputable section
namespace OrdinaryReduction
universe u
namespace PrimeData
open Real
variable {V : Type u} (P : PrimeData V) {S : Set V} {g : ℕ}


/-- The expected normalization is log x / x, also for the count of *all* places. -/
def normalized (count : ℝ → ℕ) (x : ℝ) : ℝ := count x * (log x / x)

theorem at_real_cutoff {a : ℝ} (lim : Tendsto (P.scaled S) atTop (𝓝 a)) :
    Tendsto (normalized fun x => (P.upto S x).card) atTop (𝓝 a) :=
  (lim.comp Real.tendsto_log_atTop).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx =>
    show P.scaled S (log x) = normalized (fun y => (P.upto S y).card) x from
      by simp [scaled, normalized, Real.exp_log hx])

/-- The first conclusion is precisely the exceptional-count estimate for
retained places, before adding back any omitted places. -/
theorem exceptional_count {B : ℕ} (htest : P.Tests g B) (hg : 0 < g) (hB : 2 ≤ B)
    (pit : P.PrimeCount) (total : P.Total) (comp : P.Transfer g) :
    Tendsto (normalized fun x => (P.upto (P.below g) x).card) atTop (𝓝 0) :=
  let q := B.factorial
  have pos : 0 < q := Nat.factorial_pos B
  have mult : ∀ k, 2 ≤ k → k ≤ B → k ∣ q :=
    fun _ hk hi => Nat.dvd_factorial (Nat.lt_of_lt_of_le (by decide) hk) hi
  have dp : 0 < TraceData.cap g q := Nat.mul_pos (by decide) (Nat.pow_pos pos)
  have hr : 0 < 1 / (100 * (TraceData.cap g q : ℝ)) :=
    one_div_pos.mpr (mul_pos (by positivity) (Nat.cast_pos.mpr dp))
  P.at_real_cutoff (P.of_windows hr pit
    (P.vanishing htest hg hB pos mult total comp hr (le_refl _)))

/-- Counts of all finite places and of good ordinary places. The lower comparison
credits only the retained ordinary places. Omitted good places can only help. -/
structure Counts (g : ℕ) where
  all : ℝ → ℕ
  good : ℝ → ℕ
  sub (x : ℝ) : good x ≤ all x
  cover (x : ℝ) : (P.upto Set.univ x).card ≤ good x + (P.upto (P.below g) x).card

theorem normalized_mono {a b : ℝ → ℕ} (h : ∀ x, a x ≤ b x) :
    ∀ᶠ x in atTop, normalized a x ≤ normalized b x :=
  (eventually_gt_atTop (1 : ℝ)).mono fun x hx =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h x))
      (div_nonneg (Real.log_pos hx).le (zero_le_one.trans hx.le))

theorem normalized_good (C : P.Counts g) (pit : P.PrimeCount)
    (all : Tendsto (normalized C.all) atTop (𝓝 1))
    (bad : Tendsto (normalized fun x => (P.upto (P.below g) x).card) atTop (𝓝 0)) :
    Tendsto (normalized C.good) atTop (𝓝 1) :=
  have retained := P.at_real_cutoff (S := Set.univ) pit
  have lower := retained.sub bad
  have lower' : Tendsto (fun x => normalized (fun y => (P.upto Set.univ y).card) x -
      normalized (fun y => (P.upto (P.below g) y).card) x) atTop (𝓝 1) := by
    simpa using lower
  tendsto_of_tendsto_of_tendsto_of_le_of_le' lower' all
    ((normalized_mono C.cover).mono fun x hx =>
      sub_le_iff_le_add.mpr (by simpa [normalized, add_mul] using hx))
    (normalized_mono C.sub)

/-- Conditional natural-density theorem. No subsequence or tolerance enters
the count functions or the choice of retained places. -/
theorem density_one (C : P.Counts g) {B : ℕ} (htest : P.Tests g B)
    (hg : 0 < g) (hB : 2 ≤ B) (pit : P.PrimeCount) (total : P.Total)
    (all : Tendsto (normalized C.all) atTop (𝓝 1)) (comp : P.Transfer g) :
    Tendsto (fun x : ℝ => (C.good x : ℝ) / C.all x) atTop (𝓝 1) :=
  have good := P.normalized_good C pit all (P.exceptional_count htest hg hB pit total comp)
  have ratio : Tendsto (normalized C.good / normalized C.all) atTop (𝓝 1) := by
    simpa using good.div all one_ne_zero
  ratio.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx =>
    mul_div_mul_right _ _ (div_pos (log_pos hx) (zero_lt_one.trans hx)).ne')

end PrimeData

end OrdinaryReduction
end
end

/- Response -/
section
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace OrdinaryReduction

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- The responses in (7.8) have their arguments exchanged before translation.
The order in the distance term can only increase. -/
theorem move_response {R₀ R₁ R₂ movement hidden eps size a B : ℝ}
    (dist : ℝ → ℝ)
    (exc : R₀ ≤ eps * size ^ 2 / 2 + R₁)
    (left : R₁ ≤ R₂ + dist a)
    (mono : ∀ s t : ℝ, 0 < s → s ≤ t → dist s ≤ dist t)
    (small : 0 < a) (ord : a ≤ B)
    (hide : R₂ ≤ movement + hidden) :
    R₀ ≤ eps * size ^ 2 / 2 + hidden + movement + dist B := by
  linarith [mono a B small ord]

/-- At each late index use the measure restricted to the product of the
small band and the nonintegral labels. A pointwise exchange with uniform
residual at most 1/2 suffices. No pointwise smallness of the distance is used. -/
theorem integrated_response [IsFiniteMeasure μ] {R F D : X → ℝ}
    (hR : Integrable R μ) (hF : Integrable F μ) (hD : Integrable D μ)
    (upper : ∀ᵐ x ∂μ, R x ≤ 1 / 2 + F x + D x) :
    μ.real Set.univ ≤ 2 * ((∫ x, |R x - 1| ∂μ) + (∫ x, F x ∂μ) + (∫ x, D x ∂μ)) :=
  have point : ∀ᵐ x ∂μ, (1 : ℝ) ≤ 2 * (|R x - 1| + F x + D x) :=
    upper.mono fun x hx => by linarith [neg_le_abs (R x - 1)]
  have he : Integrable (fun x => |R x - 1|) μ :=
    (hR.sub (integrable_const 1)).abs
  have int := integral_mono_ae (integrable_const (1 : ℝ))
    (((he.add hF).add hD).const_mul 2) point
  by simpa only [integral_const, smul_eq_mul, Pi.add_apply, mul_one, integral_const_mul,
    integral_add (f := fun x => |R x - 1| + F x) (he.add hF) hD, integral_add he hF] using int

/-- With the label fixed, the right translate of the small band is measured
by a submeasure of the large band. This estimate needs no independence. -/
theorem translated_integral {ν : Measure X} {shift : X → X} {F : X → ℝ}
    (meas : AEMeasurable shift μ) (dom : μ.map shift ≤ ν)
    (pos : 0 ≤ᵐ[ν] F) (int : Integrable F ν) :
    (∫ x, F (shift x) ∂μ) ≤ ∫ y, F y ∂ν :=
  (integral_map meas (int.mono_measure dom).aestronglyMeasurable).symm.trans_le
    (integral_mono_measure dom pos int)

/-- Restricting the labels at a given prime and then summing in the prime.
The full-domain integral is required uniformly only on the current window.
Both the window and the restriction within each prime may vary with n. -/
theorem weighted_restriction {ι : Type} (I : ℕ → Finset ι) (w : ι → ℝ)
    (full part : ℕ → ι → Measure X) (D : ℕ → ι → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) {bound : ℝ} (hb : ∀ᶠ n in atTop, ∑ i ∈ I n, w i ≤ bound)
    (dom : ∀ n, ∀ i ∈ I n, part n i ≤ full n i)
    (pos : ∀ n, ∀ i ∈ I n, 0 ≤ᵐ[full n i] D n i)
    (int : ∀ n, ∀ i ∈ I n, Integrable (D n i) (full n i))
    {err : ℕ → ℝ} (herr : 0 ≤ err) (tiny : Tendsto err atTop (𝓝 0))
    (thin : ∀ᶠ n in atTop, ∀ i ∈ I n, (∫ x, D n i x ∂full n i) ≤ err n) :
    Tendsto (fun n => ∑ i ∈ I n, w i * ∫ x, D n i x ∂part n i) atTop (𝓝 0) :=
  have limit : Tendsto (fun n => bound * err n) atTop (𝓝 0) := by
    simpa using tiny.const_mul bound
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
    (Eventually.of_forall fun n => Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i) (integral_nonneg_of_ae
        ((pos n i hi).filter_mono (ae_mono (dom n i hi)))))
    ((hb.and thin).mono fun n hn =>
      calc
        _ ≤ ∑ i ∈ I n, w i * err n :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            ((integral_mono_measure (dom n i hi) (pos n i hi) (int n i hi)).trans (hn.2 i hi))
            (hw i)
        _ = (∑ i ∈ I n, w i) * err n := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hn.1 (herr n))

/-- Data on the restricted product (band, label). The measure may change at
each center. Its total is the band volume times the arithmetic child mass.
The error estimates below concern actual integrals over those varying sets. -/
structure Probe (X : Type) [MeasurableSpace X] (mass : ℕ → ℝ) where
  ν : ℕ → Measure X
  finite (n : ℕ) : IsFiniteMeasure (ν n)
  volume : ℝ
  pos : 0 < volume
  normalization (n : ℕ) : (ν n).real Set.univ = volume * mass n
  response : ℕ → X → ℝ
  movement : ℕ → X → ℝ
  distance : ℕ → X → ℝ
  intR (n : ℕ) : Integrable (response n) (ν n)
  intF (n : ℕ) : Integrable (movement n) (ν n)
  intD (n : ℕ) : Integrable (distance n) (ν n)
  exchange : ∀ᶠ n in atTop, ∀ᵐ x ∂ν n,
    response n x ≤ 1 / 2 + movement n x + distance n x
  concentrate : Tendsto (fun n => ∫ x, |response n x - 1| ∂ν n) atTop (𝓝 0)
  move : Tendsto (fun n => ∫ x, movement n x ∂ν n) atTop (𝓝 0)
  thin : Tendsto (fun n => ∫ x, distance n x ∂ν n) atTop (𝓝 0)

theorem Probe.conclusion {mass : ℕ → ℝ} (P : Probe X mass) (hn : 0 ≤ mass) :
    Tendsto mass atTop (𝓝 0) :=
  let err (n : ℕ) := 2 * ((∫ x, |P.response n x - 1| ∂P.ν n) +
      (∫ x, P.movement n x ∂P.ν n) + (∫ x, P.distance n x ∂P.ν n))
  have small : Tendsto (fun n => err n / P.volume) atTop (𝓝 0) := by
    simpa [err] using (((P.concentrate.add P.move).add P.thin).const_mul 2).div_const P.volume
  have upper : ∀ᶠ n in atTop, mass n ≤ err n / P.volume :=
    P.exchange.mono fun n h =>
      letI : IsFiniteMeasure (P.ν n) := P.finite n
      (le_div_iff₀ P.pos).mpr
        (((mul_comm _ _).trans (P.normalization n).symm).trans_le
          (integrated_response (P.intR n) (P.intF n) (P.intD n) h))
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (Eventually.of_forall hn) upper

namespace PrimeData
variable {V : Type} (P : PrimeData V) {g : ℕ}

/-- The exact moving-label obligation in §7. The input is a positive parent
mass on any divergent sequence. The output must control the child domain
and its three errors, without assuming its mass tends to zero. -/
def Probes (g : ℕ) : Prop :=
  ∀ (h k : ℕ), 1 ≤ h → h ≤ g → 2 ≤ k →
    ∀ r : ℝ, 0 < r → r ≤ 1 / (100 * (k : ℝ)) →
      ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ P.mass r (P.integral h 1) (k * T n)) →
        ∃ (Y : Type) (_ : MeasurableSpace Y),
          Nonempty (Probe Y (fun n => P.mass r (P.integral h k)ᶜ (T n)))

theorem transfer_of_probes (supply : P.Probes g) : P.Transfer g :=
  fun h k hh hg hk r hr hw T ht positive =>
    let ⟨Y, space, ⟨Q⟩⟩ := supply h k hh hg hk r hr hw T ht positive
    letI : MeasurableSpace Y := space
    Q.conclusion (fun n => P.mass_nonneg _ _ (T n))

end PrimeData

end OrdinaryReduction
end
end

/- Geometry -/
section
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField Filter
open scoped MonObj Topology
noncomputable section
namespace OrdinaryGeometry

variable {L : Type} [Field L] [NumberField L]

theorem bounded_places_finite (S : Set (FinitePlace L)) (x : ℝ) :
    {v | v ∈ S ∧ (absNorm v : ℝ) ≤ x}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
    (S := 𝓞 L) ⌊x⌋₊).subset fun _ hv => Nat.le_floor hv.2

theorem count_le_all (S : Set (FinitePlace L)) (x : ℝ) :
    count S x ≤ count (L := L) Set.univ x :=
  Set.ncard_le_ncard (fun v hv => ⟨Set.mem_univ v, hv.2⟩) (bounded_places_finite _ _)

end OrdinaryGeometry
end
end

/- Bridge -/
section
open Filter NumberField CategoryTheory OrdinaryReduction
open scoped Topology
noncomputable section
namespace OrdinaryGeometry

variable {V : Type} {L : Type} [Field L] [NumberField L] {g B : ℕ}

/-- A realization relates the retained prime labels to actual finite places.
Injectivity prevents a single place from being counted with extra multiplicity.
The full-rank implication is a separate geometric obligation. -/
structure Realization (P : PrimeData V) (g : ℕ) (S : Set (FinitePlace L)) where
  place : V → FinitePlace L
  injective : Function.Injective place
  norm (v : V) : absNorm (place v) = P.prime v
  ordinary (v : V) : P.rank v = g → place v ∈ S

variable {P : PrimeData V} {S : Set (FinitePlace L)}

theorem Realization.cover (R : Realization P g S) (ht : P.Tests g B) (x : ℝ) :
    (P.upto Set.univ x).card ≤ count S x + (P.upto (P.below g) x).card :=
  let U := (P.upto Set.univ x : Set V)
  let Bad := (P.upto (P.below g) x : Set V)
  let G := {w | w ∈ S ∧ (absNorm w : ℝ) ≤ x}
  have sub : R.place '' U ⊆ G ∪ R.place '' Bad :=
    fun _ ⟨v, hv, eqWitness⟩ =>
      have le := (P.mem_upto.mp hv).1
      have inc : R.place v ∈ G ∪ R.place '' Bad :=
        if e : P.rank v = g then
          Or.inl ⟨R.ordinary v e, (congrArg (Nat.cast : ℕ → ℝ) (R.norm v)).trans_le le⟩
        else
          Or.inr ⟨v, P.mem_upto.mpr ⟨le, Nat.lt_of_le_of_ne (ht.bound v) e⟩, rfl⟩
      eqWitness ▸ inc
  have fin : (G ∪ R.place '' Bad).Finite :=
    (bounded_places_finite S x).union ((Finset.finite_toSet _).image R.place)
  calc
    _ = (R.place '' U).ncard :=
      ((Set.ncard_image_of_injective U R.injective).trans (Set.ncard_coe_finset _)).symm
    _ ≤ (G ∪ R.place '' Bad).ncard := Set.ncard_le_ncard sub fin
    _ ≤ G.ncard + (R.place '' Bad).ncard := Set.ncard_union_le _ _
    _ = _ := congrArg (G.ncard + ·)
      ((Set.ncard_image_of_injective Bad R.injective).trans (Set.ncard_coe_finset _))

/-- The denominator runs over every finite place, with no good-reduction,
degree or splitting restriction. -/
def Realization.counts (R : Realization P g S) (ht : P.Tests g B) : P.Counts g where
  all := count (L := L) Set.univ
  good := count S
  sub := count_le_all S
  cover := R.cover ht

theorem Realization.natural (R : Realization P g S) (ht : P.Tests g B)
    (hg : 0 < g) (hB : 2 ≤ B) (pit : P.PrimeCount) (total : P.Total)
    (all : Tendsto (PrimeData.normalized (count (L := L) Set.univ)) atTop (𝓝 1))
    (comp : P.Transfer g) : NaturalOne S :=
  P.density_one (R.counts ht) ht hg hB pit total all comp

/-- Data still to be constructed over the chosen field. The first map embeds
retained places in the full spectrum. It only uses ordinarity at full rank. -/
structure ArithmeticInput (E : Type) [Field E] [NumberField E] (g : ℕ)
    (S : Set (FinitePlace E)) where
  V : Type
  P : PrimeData V
  degree_eq : P.degree = Module.finrank ℚ E
  realized : Realization P g S
  B : ℕ
  two : 2 ≤ B
  localData : P.LocalInput g B
  primeCount : P.PrimeCount
  windows : P.Total
  probes : P.Probes g

/-- This producer must choose its field once, before any cutoff or tolerance.
Its intended witness is the connected monodromy field. -/
def Construction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
    ∀ (A : Over (Base F)) [GrpObj A], Abelian g A →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
        (_ : FiniteDimensional F E),
        Nonempty (ArithmeticInput E g (goodOrdinary (L := E) g A))

/-- The outstanding analytic facts on number fields, separate from the
trace comparisons. -/
def PrimeIdealAsymptotic : Prop :=
  ∀ (E : Type) [Field E] [NumberField E],
    Tendsto (PrimeData.normalized (count (L := E) Set.univ)) atTop (𝓝 1)

def DirichletPassage : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (S : Set (FinitePlace E)),
    NaturalOne S → NumberField.Set.HasDirichletDensity S 1

/-- Explicit conditional reduction to the closed geometric target.
None of the three premises is postulated as a constant. -/
theorem potential_of_inputs (supply : Construction)
    (pit : PrimeIdealAsymptotic) (passage : DirichletPassage) :
    PotentialDensityOne :=
  fun F _ _ g hg A _ ha =>
    let ⟨E, fieldE, numE, algE, finE, ⟨D⟩⟩ := supply F g hg A ha
    letI : Field E := fieldE
    letI : NumberField E := numE
    letI : Algebra F E := algE
    have result : NaturalOne (goodOrdinary (L := E) g A) :=
      D.realized.natural D.localData.tests hg D.two D.primeCount D.windows (pit E)
        (D.P.transfer_of_probes D.probes)
    ⟨E, fieldE, numE, algE, finE, result, passage E _ result⟩

end OrdinaryGeometry
end
end

/- Connected -/
section
open CategoryTheory AlgebraicGeometry NumberField
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry

/-- Construction still required to instantiate the arithmetic reduction
on the connected monodromy field. -/
def ConnectedConstruction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 0 < d →
    ∀ (B : Over (Base K)) [GrpObj B], Abelian d B →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
        (_ : FiniteDimensional K E),
        IsConnectedField E B d ∧
        Nonempty (ArithmeticInput E d (goodOrdinary (L := E) d B))

theorem connected_of_inputs (supply : ConnectedConstruction)
    (pit : PrimeIdealAsymptotic) (passage : DirichletPassage) :
    ConnectedDensityOne :=
  fun K _ _ d hd B _ hb =>
    let ⟨E, fieldE, numE, algE, finE, conn, ⟨D⟩⟩ := supply K d hd B hb
    letI : Field E := fieldE
    letI : NumberField E := numE
    letI : Algebra K E := algE
    have result : NaturalOne (goodOrdinary (L := E) d B) :=
      D.realized.natural D.localData.tests hd D.two D.primeCount D.windows (pit E)
        (D.P.transfer_of_probes D.probes)
    ⟨E, fieldE, numE, algE, finE, conn, result, passage E _ result⟩

theorem potential_of_connected (h : ConnectedDensityOne) : PotentialDensityOne :=
  fun K _ _ d hd B _ hb =>
    let ⟨E, fieldE, numE, algE, finE, _, result⟩ := h K d hd B hb
    ⟨E, fieldE, numE, algE, finE, result⟩

end OrdinaryGeometry
end
end

/- Layer -/
section
open Filter Real
open scoped Topology
noncomputable section
namespace SeriesComparison

/-- A norm catalogue with finite sublevel sets. -/
structure Norms (ι : Type) where
  N : ι → ℕ
  positive (i : ι) : 1 ≤ N i
  finite (n : ℕ) : {i | N i ≤ n}.Finite

def w (s : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-s)
def diff (s : ℝ) (n : ℕ) := w s (n+1) - w s (n+2)
def kernel (s : ℝ) (a n : ℕ) := w s (max a (n+1)) - w s (max a (n+2))

variable {s : ℝ}

theorem w_mono (hs : 0 < s) {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : w s b ≤ w s a :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h) (neg_nonpos.mpr hs.le)

theorem diff_nn (hs : 0 < s) (n : ℕ) : 0 ≤ diff s n :=
  sub_nonneg.mpr (w_mono hs (Nat.succ_pos n) (Nat.le_succ _))

theorem kernel_nn (hs : 0 < s) (a n : ℕ) : 0 ≤ kernel s a n :=
  sub_nonneg.mpr (w_mono hs (le_trans (Nat.succ_pos n) (le_max_right _ _))
    (max_le_max_left _ (Nat.le_succ _)))

theorem row (hs : 0 < s) {a : ℕ} (ha : 1 ≤ a) : HasSum (kernel s a) (w s a) :=
  have t : Tendsto (fun n : ℕ => (max a (n+1) : ℕ) : ℕ → ℝ) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun n => Nat.cast_le.mpr ((Nat.le_succ n).trans (le_max_right _ _)))
      tendsto_natCast_atTop_atTop
  have E (n : ℕ) : ∑ i ∈ Finset.range n, kernel s a i = w s a - w s (max a (n+1)) :=
    (Finset.sum_range_sub' (fun k => w s (max a (k+1))) n).trans
      (congrArg (fun x => w s x - w s (max a (n+1))) (max_eq_left ha))
  (hasSum_iff_tendsto_nat_of_nonneg (kernel_nn hs a) _).mpr
    (by simpa only [E, sub_zero, Function.comp_def, w] using
      (tendsto_const_nhds (x := w s a)).sub ((tendsto_rpow_neg_atTop hs).comp t))

theorem diff_sum (hs : 0 < s) : HasSum (diff s) 1 :=
  have k : kernel s 1 = diff s :=
    funext fun n => by simp only [kernel, diff, max_eq_right (show 1 ≤ n+1 from Nat.succ_pos _),
      max_eq_right (show 1 ≤ n+2 from Nat.succ_pos _)]
  by simpa only [k, w, Nat.cast_one, Real.one_rpow] using row hs (a := 1) le_rfl

variable {ι κ : Type}

namespace Norms

def C (P : Norms ι) (n : ℕ) : ℝ := ({i | P.N i ≤ n}.ncard : ℝ)

def Z (P : Norms ι) (s : ℝ) : ℝ := ∑' i, w s (P.N i)

def Series (P : Norms ι) (s : ℝ) := Summable (fun i => w s (P.N i))

theorem vanish (P : Norms ι) (s : ℝ) (n : ℕ) :
    ∀ i ∉ (P.finite (n+1)).toFinset, kernel s (P.N i) n = 0 :=
  fun i hi =>
    have lt : n+1 < P.N i := Nat.lt_of_not_ge
      (fun h => hi ((P.finite (n+1)).mem_toFinset.mpr h))
    by simp only [kernel, max_eq_left lt.le, max_eq_left (Nat.succ_le_of_lt lt), sub_self]

theorem column (P : Norms ι) (s : ℝ) (n : ℕ) :
    ∑' i, kernel s (P.N i) n = P.C (n+1) * diff s n :=
  calc
    _ = ∑ i ∈ (P.finite (n+1)).toFinset, kernel s (P.N i) n := tsum_eq_sum (P.vanish s n)
    _ = ∑ _i ∈ (P.finite (n+1)).toFinset, diff s n :=
      Finset.sum_congr rfl fun i hi =>
        have le : P.N i ≤ n+1 := (P.finite (n+1)).mem_toFinset.mp hi
        by simp only [kernel, diff, max_eq_right le, max_eq_right (le.trans (Nat.le_succ _))]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, C,
      Set.ncard_eq_toFinset_card _ (P.finite (n+1))]

def Pair (P : Norms ι) (s : ℝ) (z : ι × ℕ) := kernel s (P.N z.1) z.2

theorem pair_left (P : Norms ι) (hs : 0 < s) : Summable (P.Pair s) ↔ P.Series s :=
  have t (i : ι) : HasSum (fun n => P.Pair s (i,n)) (w s (P.N i)) := row hs (a := P.N i) (P.positive i)
  have f : 0 ≤ P.Pair s := fun z => kernel_nn hs (P.N z.1) z.2
  have eqWitness : (fun i => ∑' n, P.Pair s (i,n)) = fun i => w s (P.N i) :=
    funext fun i => (t i).tsum_eq
  have r : ∀ i, Summable (fun n => P.Pair s (i,n)) := fun i => (t i).summable
  (summable_prod_of_nonneg f).trans <| (and_iff_right r).trans (congrArg Summable eqWitness).to_iff

theorem pair_right (P : Norms ι) (hs : 0 < s) :
    Summable (P.Pair s) ↔ Summable (fun n => P.C (n+1) * diff s n) :=
  have eqWitness : Summable (P.Pair s) ↔ Summable (fun z : ℕ × ι => P.Pair s z.swap) :=
    ⟨Summable.prod_symm, fun h => h.prod_symm⟩
  have f : 0 ≤ (fun z : ℕ × ι => P.Pair s z.swap) := fun z => kernel_nn hs (P.N z.2) z.1
  eqWitness.trans <| (summable_prod_of_nonneg f).trans <|
    (and_iff_right (fun n => summable_of_ne_finset_zero (P.vanish s n))).trans
      (congrArg Summable (funext (P.column s))).to_iff

theorem layer (P : Norms ι) (hs : 0 < s) (h : P.Series s) :
    P.Z s = ∑' n, P.C (n+1) * diff s n :=
  calc
    _ = ∑' i, ∑' n, kernel s (P.N i) n :=
      tsum_congr fun i => (row hs (P.positive i)).tsum_eq.symm
    _ = ∑' n, ∑' i, kernel s (P.N i) n :=
      (Summable.tsum_comm (f := fun i n => kernel s (P.N i) n)
        ((P.pair_left hs).mpr h)).symm
    _ = _ := tsum_congr (P.column s)

theorem compare {P : Norms ι} {Q : Norms κ} (hs : 0 < s) {c b : ℝ}
    (h : ∀ n, P.C n ≤ c * Q.C n + b) (hQ : Q.Series s) :
    P.Series s ∧ P.Z s ≤ c * Q.Z s + b :=
  let D := diff s
  let G (n : ℕ) := Q.C (n+1) * D n
  let H (n : ℕ) := P.C (n+1) * D n
  have sm : Summable G := (Q.pair_right hs).mp ((Q.pair_left hs).mpr hQ)
  have sd : Summable D := (diff_sum hs).summable
  have up : Summable (fun n => c * G n + b * D n) := (sm.mul_left c).add (sd.mul_left b)
  have nonneg (n : ℕ) : 0 ≤ H n := mul_nonneg (Nat.cast_nonneg _) (diff_nn hs n)
  have bound (n : ℕ) : H n ≤ c * G n + b * D n :=
    (mul_le_mul_of_nonneg_right (h (n+1)) (diff_nn hs n)).trans_eq
      ((add_mul _ _ _).trans (congrArg (· + b * D n) (mul_assoc c _ _)))
  have sh : Summable H := Summable.of_nonneg_of_le nonneg bound up
  have hP : P.Series s := (P.pair_left hs).mp ((P.pair_right hs).mpr sh)
  ⟨hP, calc
    _ = ∑' n, H n := P.layer hs hP
    _ ≤ ∑' n, (c * G n + b * D n) := sh.tsum_le_tsum bound up
    _ = (∑' n, c * G n) + ∑' n, b * D n := (sm.mul_left c).tsum_add (sd.mul_left b)
    _ = c * (∑' n, G n) + b * (∑' n, D n) := congrArg₂ (· + ·)
      (sm.tsum_mul_left c) (sd.tsum_mul_left b)
    _ = _ := congrArg₂ (· + ·) (congrArg (c * ·) (Q.layer hs hQ).symm)
      ((congrArg (b * ·) (diff_sum hs).tsum_eq).trans (mul_one b))⟩

theorem mono (P : Norms ι) : Monotone P.C :=
  fun _ b h => Nat.cast_le.mpr
    (Set.ncard_le_ncard (fun _ hi => le_trans hi h) (P.finite b))

theorem cover {P : Norms ι} {Q : Norms κ}
    (h : Tendsto (fun n => P.C n / Q.C n) atTop (𝓝 1)) {c : ℝ} (hc : 0 < c) (hl : c < 1) :
    ∃ b, ∀ n, Q.C n ≤ c⁻¹ * P.C n + b :=
  let ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hl))
  have pos (n : ℕ) : 0 ≤ c⁻¹ * P.C n := mul_nonneg (inv_nonneg.mpr hc.le) (Nat.cast_nonneg _)
  ⟨Q.C N, fun n =>
    if le : N ≤ n then
      have q : 0 < Q.C n := lt_of_le_of_ne (Nat.cast_nonneg _) (fun e =>
        (hc.trans (hN n le)).ne (by rw [← e, div_zero]))
      le_add_of_le_of_nonneg
        ((le_inv_mul_iff₀ hc).mpr ((lt_div_iff₀ q).mp (hN n le)).le)
        (Nat.cast_nonneg _)
    else le_add_of_nonneg_of_le (pos n) (Q.mono (Nat.le_of_not_ge le))⟩

/-- Natural density one transfers to the ratio of Dirichlet series whenever
the ambient series converges on (1,∞) and diverges as s tends to 1 from above. -/
theorem transfer {P : Norms ι} {Q : Norms κ}
    (sub : ∀ n, P.C n ≤ Q.C n)
    (h : Tendsto (fun n => P.C n / Q.C n) atTop (𝓝 1))
    (conv : ∀ s, 1 < s → Q.Series s) (pole : Tendsto Q.Z (𝓝[>] 1) atTop) :
    Tendsto (fun s => P.Z s / Q.Z s) (𝓝[>] 1) (𝓝 1) :=
  have basic (s : ℝ) (hs : 1 < s) : P.Series s ∧ P.Z s ≤ Q.Z s :=
    have H (n : ℕ) : P.C n ≤ 1 * Q.C n + 0 := by simpa using sub n
    by simpa using compare (zero_lt_one.trans hs) H (conv s hs)
  have region : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s ∧ 0 < Q.Z s :=
    (eventually_mem_nhdsWithin).and (pole.eventually_gt_atTop 0)
  have lower (a : ℝ) (ha : a < 1) : ∀ᶠ s in 𝓝[>] (1 : ℝ), a < P.Z s / Q.Z s :=
    let ⟨c, hmax, lt⟩ := exists_between (max_lt ha zero_lt_one)
    have pos := lt_of_le_of_lt (le_max_right _ _) hmax
    have ac := lt_of_le_of_lt (le_max_left _ _) hmax
    let ⟨b, hb⟩ := cover h pos lt
    have close := (pole.const_div_atTop (c*b)).eventually (gt_mem_nhds (sub_pos.mpr ac))
    (region.and close).mono fun s ⟨⟨hs,hq⟩,hd⟩ =>
      have bound := (compare (zero_lt_one.trans hs) hb (basic s hs).1).2
      have m := mul_le_mul_of_nonneg_left bound pos.le
      have le : c * Q.Z s ≤ P.Z s + c * b :=
        by simpa only [mul_add, mul_inv_cancel_left₀ pos.ne'] using m
      (lt_div_iff₀ hq).mpr (by linarith [(div_lt_iff₀ hq).mp hd])
  tendsto_order.mpr ⟨lower, fun b hb => region.mono fun s hs =>
    lt_of_le_of_lt ((div_le_one hs.2).mpr (basic s hs.1).2) hb⟩

end Norms

end SeriesComparison
end
end

/- Passage -/
section
open Filter NumberField SeriesComparison ClassFieldTheory
open scoped Topology
noncomputable section
namespace OrdinaryGeometry

variable {E : Type} [Field E] [NumberField E]

def normSeries (S : Set (FinitePlace E)) : Norms S where
  N v := absNorm v.val
  positive v := Nat.pos_of_ne_zero (fun e => v.val.ne_bot (Ideal.absNorm_eq_zero_iff.mp e))
  finite n :=
    ((bounded_places_finite S (n : ℝ)).preimage
      ((Subtype.val_injective (p := fun v => v ∈ S)).injOn)).subset fun v h =>
        ⟨v.property, Nat.cast_le.mpr h⟩

theorem series_count (S : Set (FinitePlace E)) (n : ℕ) :
    (normSeries S).C n = count S (n : ℝ) :=
  have t := Set.ncard_subtype (fun v => v ∈ S) {v | absNorm v ≤ n}
  have eqWitness : {v | absNorm v ≤ n} ∩ Set.ofPred (fun v => v ∈ S) =
      {v | v ∈ S ∧ (absNorm v : ℝ) ≤ (n : ℝ)} :=
    Set.ext fun _ => ⟨fun h => ⟨h.2, Nat.cast_le.mpr h.1⟩, fun h => ⟨Nat.cast_le.mp h.2, h.1⟩⟩
  congrArg (Nat.cast : ℕ → ℝ) (t.trans (congrArg Set.ncard eqWitness))

theorem series_converges (S : Set (FinitePlace E)) (s : ℝ) (hs : 1 < s) :
    (normSeries S).Series s :=
  (summable_primeNorm_rpow (K := E) s hs).comp_injective (i := (Subtype.val : S → FinitePlace E)) Subtype.val_injective

theorem series_pole (E : Type) [Field E] [NumberField E] :
    Tendsto (normSeries (Set.univ : Set (FinitePlace E))).Z (𝓝[>] 1) atTop :=
  let ⟨C, hC⟩ := BoundedNearOne.exists_abs_re_le (hasBoundedErrorDensity_true (K := E))
  tendsto_atTop.2 fun b =>
    (hC.and (tendsto_logPole.eventually_ge_atTop (b + C))).mono fun s h =>
      have le : |(normSeries (Set.univ : Set (FinitePlace E))).Z s - logPole s| ≤ C :=
        by simpa only [primeSum_primeIndicator, one_mul, Complex.sub_re, Complex.ofReal_re]
          using! h.1
      by linarith [(abs_le.mp le).1, h.2]

/-- For every number field, relative natural density one implies
Mathlib's Dirichlet density one, over all nonzero primes. -/
theorem dirichletPassage : DirichletPassage :=
  fun K _ _ S h =>
    let U : Set (FinitePlace K) := Set.univ
    have sub (n : ℕ) : (normSeries S).C n ≤ (normSeries U).C n :=
      (series_count S n).trans_le ((Nat.cast_le.mpr (count_le_all S n)).trans_eq
        (series_count U n).symm)
    have ratio : Tendsto (fun n => (normSeries S).C n / (normSeries U).C n) atTop (𝓝 1) :=
      (Tendsto.comp (g := fun x => (count S x : ℝ) / count U x) h
        (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)).congr' (Eventually.of_forall fun n =>
        (congrArg₂ (· / ·) (series_count S n) (series_count U n)).symm)
    have hz : Tendsto (fun s => (normSeries S).Z s / (normSeries U).Z s)
        (𝓝[>] 1) (𝓝 1) :=
      Norms.transfer (P := normSeries S) (Q := normSeries U)
        sub ratio (series_converges U) (series_pole K)
    hz

theorem connected_of_construction_pit (supply : ConnectedConstruction)
    (pit : PrimeIdealAsymptotic) : ConnectedDensityOne :=
  connected_of_inputs supply pit dirichletPassage

end OrdinaryGeometry
end
end

/- CountingError -/
section
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace OrdinaryGeometry.PIT

def rationalError (x : ℝ) :=
  (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x - Chebyshev.theta x

def powerError (x : ℝ) := Chebyshev.psi x - Chebyshev.theta x

def fiberBound (d x : ℝ) (n : ℕ) :=
  if n.Prime then d * (log x - log n) else
    log x / log 2 * (d * ArithmeticFunction.vonMangoldt n)

theorem boundSum (d x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, fiberBound d x n =
    d * rationalError x + log x / log 2 * (d * powerError x) :=
  have I : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ :=
    Finset.ext fun n => by simp only [mem_Icc, mem_Ioc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  have P : ∑ n ∈ Icc 1 ⌊x⌋₊ with n.Prime, d * (log x - log n) = d * rationalError x :=
    by rw [← Nat.primesLE_eq_filter_Icc_one, ← mul_sum, sum_sub_distrib,
      sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
      ← Chebyshev.theta_eq_sum_primesLE, rationalError]
  have Q : ∑ n ∈ Icc 1 ⌊x⌋₊ with ¬ n.Prime,
      log x / log 2 * (d * ArithmeticFunction.vonMangoldt n) =
      log x / log 2 * (d * powerError x) :=
    by rw [I, ← mul_sum, ← mul_sum, ← Chebyshev.psi_sub_theta_eq_sum_not_prime, powerError]
  by simp only [fiberBound, sum_ite, P, Q]

theorem rationalLimit :
    Tendsto (fun x => rationalError x / x) atTop (𝓝 0) :=
  Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.congr'
    ((eventually_ge_atTop (2 : ℝ)).mono fun x hx =>
      have hl : 0 < log x := Real.log_pos (by linarith)
      by simp only [rationalError, Chebyshev.primeCounting_eq_theta_div_log_add_integral hx,
        div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ hl.ne', add_sub_cancel_left])

theorem logSqrt : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) :=
  by simpa only [Real.sqrt_eq_rpow] using
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero

/-- From a weighted estimate and a bound on each rational norm fiber to
all-cutoff asymptotics. This also applies after restricting to prime norms. -/
theorem removeWeights (d : ℝ) (hd : 0 ≤ d) (N W : ℝ → ℝ)
    (hlim : Tendsto (fun x => W x / x) atTop (𝓝 1))
    (herr : ∀ x : ℝ, 2 ≤ x → |N x * log x - W x| ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, fiberBound d x n) :
    Tendsto (fun x => N x * (log x / x)) atTop (𝓝 1) :=
  let ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have t : Tendsto (fun x : ℝ =>
      d * (rationalError x / x) + (d * C / log 2) * (log x / √x)) atTop (𝓝 0) :=
    by simpa only [mul_zero, add_zero] using
      (rationalLimit.const_mul d).add (logSqrt.const_mul (d * C / log 2))
  have E : Tendsto (fun x => N x * (log x / x) - W x / x) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop (2 : ℝ)).mono fun x hx =>
      have xp : 0 < x := by linarith
      have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC x) hd)
        (show 0 ≤ log x / log 2 from div_nonneg
          (log_nonneg (by linarith)) (log_nonneg (by norm_num)))
      have e : log x / √x = log x * √x / x :=
        (div_eq_div_iff (Real.sqrt_pos.mpr xp).ne' xp.ne').mpr
          (by rw [mul_assoc, Real.mul_self_sqrt xp.le])
      have b := ((herr x hx).trans_eq (boundSum d x)).trans (add_le_add le_rfl u)
      calc
        ‖N x * (log x / x) - W x / x‖ = |N x * log x - W x| / x :=
          by rw [← mul_div_assoc, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos xp]
        _ ≤ _ := div_le_div_of_nonneg_right b xp.le
        _ = d * (rationalError x / x) + (d * C / log 2) * (log x / √x) :=
          by
            rw [e]
            ring) t
  by simpa only [sub_add_cancel, zero_add] using E.add hlim

end OrdinaryGeometry.PIT
end
end

/- DirectWindows -/
section
open Filter
open scoped Topology
noncomputable section
namespace OrdinaryReduction
universe u
namespace PrimeData
open Real
variable {V : Type u} (P : PrimeData V) {r : ℝ} {D g : ℕ} {S : Set V} {T : ℕ → ℝ}

/-- The full window needs only a positive lower mass, so the retained
count asymptotic suffices. The factor of two comes from the last slice. -/
theorem positiveWindow (pit : P.PrimeCount) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, c ≤ P.mass r Set.univ t :=
  have limit : Tendsto (P.scaled Set.univ) atTop (𝓝 1) := pit
  have shift : Tendsto (fun t : ℝ => t - r) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-r) tendsto_id
  have gap : Tendsto (fun t => P.scaled Set.univ t -
      P.scaled Set.univ (t-r) * (exp (-r) * (t / (t-r)))) atTop (𝓝 (1 - exp (-r))) :=
    by simpa only [one_mul, Function.comp_def] using
      limit.sub ((limit.comp shift).mul (scale_ratio_limit r))
  have pos := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have m : (0 : ℝ) < 2 * P.degree := mul_pos zero_lt_two (Nat.cast_pos.mpr P.degPos)
  ⟨_, div_pos (half_pos pos) m,
    ((eventually_gt_atTop (2*r)).and (gap.eventually_const_lt (half_lt_self pos))).mono
      fun t ht => (div_le_iff₀' m).mpr (ht.2.le.trans
        (sub_le_iff_le_add'.mpr (P.scaled_step Set.univ hr ht.1)))⟩

theorem richOfPrimeCount (pit : P.PrimeCount) (ht : Tendsto T atTop atTop)
    (hr : 0 < r) (pos : 0 < D) (d : ℕ) (hd : d ∣ D) :
    (P.windows r T).rich d Set.univ :=
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd pos)
  let ⟨c, hc, h⟩ := P.positiveWindow pit hr
  ⟨c, hc, (ht.atTop_div_const dp).eventually h⟩

theorem vanishFromCounts {B q : ℕ} (htest : P.Tests g B) (hg : 0 < g) (hB : 2 ≤ B)
    (hq : 0 < q) (mult : ∀ k, 2 ≤ k → k ≤ B → k ∣ q)
    (pit : P.PrimeCount) (comp : P.Transfer g)
    (hr : 0 < r) (width : r ≤ 1 / (100 * (TraceData.cap g q : ℝ))) :
    Tendsto (P.mass r (P.below g)) atTop (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun t =>
    ha.trans_le (P.mass_nonneg _ _ t), fun c hc => Classical.byContradiction fun fail =>
    have late := frequently_atTop.mp (not_eventually.mp fail)
    let T (n : ℕ) := (late n).choose
    have large : Tendsto T atTop atTop :=
      tendsto_atTop_mono (fun n => (late n).choose_spec.1) tendsto_natCast_atTop_atTop
    have rich : (P.windows r T).rich 1 (P.below g) :=
      ⟨c, hc, Eventually.of_forall fun n =>
        have center : T n / (↑(1 : ℕ) : ℝ) = T n := by simp
        have bad : c ≤ P.mass r (P.below g) (T n) := le_of_not_gt (late n).choose_spec.2
        show c ≤ P.mass r (P.below g) (T n / (↑(1 : ℕ) : ℝ)) from center.symm ▸ bad⟩
    have pos : 0 < TraceData.cap g q := Nat.mul_pos (by decide) (Nat.pow_pos hq)
    P.toTraceData.descent _ htest hg hB hq mult
      (P.richOfPrimeCount pit large hr pos) (P.comparison comp large hr width) rich⟩

theorem exceptionalFromCounts {B : ℕ} (htest : P.Tests g B) (hg : 0 < g) (hB : 2 ≤ B)
    (pit : P.PrimeCount) (comp : P.Transfer g) :
    Tendsto (normalized fun x => (P.upto (P.below g) x).card) atTop (𝓝 0) :=
  let q := B.factorial
  have pos : 0 < q := Nat.factorial_pos B
  have mult : ∀ k, 2 ≤ k → k ≤ B → k ∣ q :=
    fun _ hk hi => Nat.dvd_factorial (Nat.lt_of_lt_of_le (by decide) hk) hi
  have dp : 0 < TraceData.cap g q := Nat.mul_pos (by decide) (Nat.pow_pos pos)
  have hr : 0 < 1 / (100 * (TraceData.cap g q : ℝ)) :=
    one_div_pos.mpr (mul_pos (by positivity) (Nat.cast_pos.mpr dp))
  P.at_real_cutoff (P.of_windows hr pit
    (P.vanishFromCounts htest hg hB pos mult pit comp hr (le_refl _)))

theorem densityFromCounts (C : P.Counts g) {B : ℕ} (htest : P.Tests g B)
    (hg : 0 < g) (hB : 2 ≤ B) (pit : P.PrimeCount)
    (all : Tendsto (normalized C.all) atTop (𝓝 1)) (comp : P.Transfer g) :
    Tendsto (fun x : ℝ => (C.good x : ℝ) / C.all x) atTop (𝓝 1) :=
  have good := P.normalized_good C pit all (P.exceptionalFromCounts htest hg hB pit comp)
  have ratio : Tendsto (normalized C.good / normalized C.all) atTop (𝓝 1) := by
    simpa using good.div all one_ne_zero
  ratio.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx =>
    mul_div_mul_right _ _ (div_pos (log_pos hx) (zero_lt_one.trans hx)).ne')

end PrimeData

end OrdinaryReduction
end
end

/- Retained -/
section
open Filter Real NumberField OrdinaryReduction CategoryTheory
open scoped Topology
noncomputable section
namespace OrdinaryGeometry

variable {V : Type} {K : Type} [Field K] [NumberField K]
variable {P : PrimeData V} {g : ℕ} {S : Set (FinitePlace K)}

def primeNorms (K : Type) [Field K] [NumberField K] : Set (FinitePlace K) :=
  {v | (absNorm v).Prime}

def Realization.cofinal (R : Realization P g S) : Prop :=
  ∀ᶠ v in cofinite, (absNorm v).Prime → v ∈ Set.range R.place

theorem Realization.upper (R : Realization P g S) (x : ℝ) :
    (P.upto Set.univ x).card ≤ count (primeNorms K) x :=
  let U := (P.upto Set.univ x : Set V)
  have he : (R.place '' U).ncard = (P.upto Set.univ x).card :=
    (Set.ncard_image_of_injective U R.injective).trans (Set.ncard_coe_finset _)
  he.symm.trans_le (Set.ncard_le_ncard (fun _ ⟨v,hv,eqWitness⟩ =>
    eqWitness ▸ (show R.place v ∈ {w | w ∈ primeNorms K ∧ (absNorm w : ℝ) ≤ x} from
      ⟨show (absNorm (R.place v)).Prime from (R.norm v).symm ▸ P.isPrime v,
        (congrArg (Nat.cast : ℕ → ℝ) (R.norm v)).trans_le (P.mem_upto.mp hv).1⟩))
    (bounded_places_finite _ _))

theorem Realization.lower {R : Realization P g S} (h : R.cofinal) :
    ∃ b : ℕ, ∀ x : ℝ, count (primeNorms K) x ≤ (P.upto Set.univ x).card + b :=
  let B := {v | ¬ ((absNorm v).Prime → v ∈ Set.range R.place)}
  have fin : B.Finite := h
  ⟨B.ncard, fun x =>
    let U := (P.upto Set.univ x : Set V)
    have sub : {v | v ∈ primeNorms K ∧ (absNorm v : ℝ) ≤ x} ⊆ R.place '' U ∪ B :=
      fun w hw => Classical.byCases
        (fun inc : (absNorm w).Prime → w ∈ Set.range R.place =>
          let ⟨v, e⟩ := inc hw.1
          have le : (P.prime v : ℝ) ≤ x :=
            (congrArg (Nat.cast : ℕ → ℝ) ((R.norm v).symm.trans (congrArg absNorm e))).trans_le hw.2
          Or.inl ⟨v, P.mem_upto.mpr ⟨le, Set.mem_univ _⟩, e⟩)
        (fun bad => Or.inr bad)
    calc
      _ ≤ (R.place '' U ∪ B).ncard :=
        Set.ncard_le_ncard sub (((Finset.finite_toSet _).image R.place).union fin)
      _ ≤ (R.place '' U).ncard + B.ncard := Set.ncard_union_le _ _
      _ = _ := congrArg (· + B.ncard)
        ((Set.ncard_image_of_injective U R.injective).trans (Set.ncard_coe_finset _))⟩

theorem Realization.primeCount {R : Realization P g S} (h : R.cofinal)
    (degreeOne : Tendsto (PrimeData.normalized (count (primeNorms K))) atTop (𝓝 1)) :
    P.PrimeCount :=
  let ⟨b, hb⟩ := Realization.lower h
  have t : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have lo : Tendsto (fun x => PrimeData.normalized (count (primeNorms K)) x -
      b * (log x / x)) atTop (𝓝 1) :=
    by simpa using degreeOne.sub (t.const_mul (b : ℝ))
  have large : Tendsto (PrimeData.normalized fun x => (P.upto Set.univ x).card) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' lo degreeOne
      ((PrimeData.normalized_mono hb).mono fun x hx =>
        sub_le_iff_le_add.mpr (by simpa [PrimeData.normalized, add_mul] using hx))
      (PrimeData.normalized_mono R.upper)
  (large.comp Real.tendsto_exp_atTop).congr' (Eventually.of_forall fun t =>
    show PrimeData.normalized (fun x => (P.upto Set.univ x).card) (exp t) =
        P.scaled Set.univ t from
      by simp [PrimeData.normalized, PrimeData.scaled])

/-- Data sufficient over a fixed field before any tolerances or cutoffs are chosen.
The retained labels cover every prime norm except for finitely many places. -/
structure RetainedInput (E : Type) [Field E] [NumberField E] (g : ℕ)
    (S : Set (FinitePlace E)) where
  V : Type
  P : PrimeData V
  degree_eq : P.degree = Module.finrank ℚ E
  realized : Realization P g S
  full : realized.cofinal
  B : ℕ
  two : 2 ≤ B
  localData : P.LocalInput g B
  probes : P.Probes g

theorem RetainedInput.natural (D : RetainedInput K g S) (hg : 0 < g)
    (degreeOne : Tendsto (PrimeData.normalized (count (primeNorms K))) atTop (𝓝 1))
    (all : Tendsto (PrimeData.normalized (count (L := K) Set.univ)) atTop (𝓝 1)) :
    NaturalOne S :=
  D.P.densityFromCounts (D.realized.counts D.localData.tests) D.localData.tests hg D.two
    (Realization.primeCount D.full degreeOne) all (D.P.transfer_of_probes D.probes)

end OrdinaryGeometry
end
end

/- IdealFibers -/
section
open Filter Real Finset NumberField OrdinaryReduction
open Science.HeckeCharacters (idealsUpTo)
open Science.Nagell Science.PrimeIdealTheorem
open scoped Classical Topology

noncomputable section
namespace OrdinaryGeometry.PIT

variable {K : Type} [Field K] [NumberField K]

def psiK (K : Type) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  ∑ I ∈ idealsUpTo K x, idealMangoldt I

def term (S : Set (FinitePlace K)) (x : ℝ) (I : Ideal (𝓞 K)) : ℝ :=
  if I ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal '' S then log x else 0

theorem countSum (S : Set (FinitePlace K)) (x : ℝ) :
    (count S x : ℝ) * log x = ∑ I ∈ idealsUpTo K x, term S x I :=
  let T := {v | v ∈ S ∧ (absNorm v : ℝ) ≤ x}
  let toI := IsDedekindDomain.HeightOneSpectrum.asIdeal (R := 𝓞 K)
  let U := (idealsUpTo K x).filter (· ∈ toI '' S)
  have he : toI '' T = (U : Set _) :=
    Set.ext fun I => ⟨fun ⟨v,hv,eqWitness⟩ =>
      eqWitness ▸ (mem_filter.mpr ⟨mem_idealsUpTo_iff.mpr ⟨v.ne_bot, hv.2⟩, ⟨v, hv.1, rfl⟩⟩ :
        toI v ∈ U), fun hi =>
      let ⟨h0, v, hv, e⟩ := mem_filter.mp (show I ∈ U from hi)
      ⟨v, ⟨hv, (congrArg (fun a => (Ideal.absNorm a : ℝ)) e).trans_le
        (mem_idealsUpTo_iff.mp h0).2⟩, e⟩⟩
  have hc : count S x = U.card :=
    (Set.ncard_image_of_injective T
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).symm.trans
      ((congrArg Set.ncard he).trans (Set.ncard_coe_finset U))
  calc
    _ = ∑ _I ∈ U, log x := by rw [sum_const, nsmul_eq_mul, hc]
    _ = _ := by simp only [U, toI, sum_filter, term]

theorem termBound (S : Set (FinitePlace K)) {x : ℝ} (hx : 2 ≤ x) (I : Ideal (𝓞 K)) :
    |term S x I - idealMangoldt I| ≤ log x / log 2 * idealMangoldt I :=
  have p : 0 < log 2 := log_pos one_lt_two
  have l : 1 ≤ log x / log 2 := (one_le_div p).2 (log_le_log zero_lt_two hx)
  have n := idealMangoldt_nonneg I
  have d := le_mul_of_one_le_left n l
  if e : I ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal '' S then
    let ⟨v, _, he⟩ := e
    have hn : (2 : ℝ) ≤ (Ideal.absNorm I : ℝ) :=
      Nat.ofNat_le_cast.mpr (he ▸ NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hlog : idealMangoldt I = log (Ideal.absNorm I) :=
      he ▸ idealMangoldt_prime v.isPrime v.ne_bot
    have hle : log x ≤ log x / log 2 * idealMangoldt I :=
      have t := mul_le_mul_of_nonneg_left (log_le_log zero_lt_two hn) (zero_le_one.trans l)
      by simpa only [hlog, div_mul_cancel₀ _ p.ne'] using t
    have q := p.trans_le (log_le_log zero_lt_two hx)
    have eqWitness : term S x I = log x := ite_eq_left e
    abs_le.mpr ⟨by linarith, by linarith⟩
  else
    by simpa only [term, ite_eq_right e, zero_sub, abs_neg, abs_of_nonneg n] using d

def fiber (K : Type) [Field K] [NumberField K] (x : ℝ) (n : ℕ) :=
  (idealsUpTo K x).filter (fun I => Ideal.absNorm I = n)

def ContainsPrimeNorms (S : Set (FinitePlace K)) := ∀ v, (absNorm v).Prime → v ∈ S

theorem fiberPrime {S : Set (FinitePlace K)} (hS : ContainsPrimeNorms S) {x : ℝ}
    (hx : 2 ≤ x) {n : ℕ} (hn : n ∈ Icc 1 ⌊x⌋₊) (hp : n.Prime) :
    |∑ I ∈ fiber K x n, (term S x I - idealMangoldt I)| ≤
      fiberBound (Module.finrank ℚ K) x n :=
  let V := fiber K x n
  have prime (I : Ideal (𝓞 K)) (hI : I ∈ V) : I.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm
      ((Nat.irreducible_iff_nat_prime _).mpr ((mem_filter.mp hI).2.symm ▸ hp))
  have eqWitness (I : Ideal (𝓞 K)) (hI : I ∈ V) : term S x I - idealMangoldt I = log x - log n :=
    let ⟨h0, he⟩ := mem_filter.mp hI
    let v : FinitePlace K := ⟨I, prime I hI, (mem_idealsUpTo_iff.mp h0).1⟩
    have mem : I ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal '' S :=
      ⟨v, hS v (show (Ideal.absNorm I).Prime from he.symm ▸ hp), rfl⟩
    by rw [term, ite_eq_left mem, idealMangoldt_prime (prime I hI) v.ne_bot, he]
  have sub : V ⊆ (idealsUpTo K x).filter (fun I => I.IsPrime ∧ Ideal.absNorm I = n) :=
    fun I hI => mem_filter.mpr ⟨(mem_filter.mp hI).1, prime I hI, (mem_filter.mp hI).2⟩
  have hm : (V.card : ℝ) ≤ Module.finrank ℚ K :=
    Nat.cast_le.mpr ((card_le_card sub).trans (card_prime_absNorm_eq_le (K := K) x n))
  have lx : 0 ≤ log x - log n :=
    sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr hp.pos)
      ((Nat.le_floor_iff (show 0 ≤ x by linarith)).mp (mem_Icc.mp hn).2))
  have sh : (∑ I ∈ V, (term S x I - idealMangoldt I)) = ∑ _I ∈ V, (log x - log n) :=
    sum_congr rfl eqWitness
  calc
    _ = (V.card : ℝ) * (log x - log n) :=
      by rw [sh, sum_const, nsmul_eq_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) lx)]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hm lx).trans_eq (ite_eq_left hp).symm

theorem fiberComposite (S : Set (FinitePlace K)) {x : ℝ} (hx : 2 ≤ x) {n : ℕ}
    (hp : ¬ n.Prime) : |∑ I ∈ fiber K x n, (term S x I - idealMangoldt I)| ≤
      fiberBound (Module.finrank ℚ K) x n :=
  let V := fiber K x n
  have pos : 0 ≤ log x / log 2 := div_nonneg
    (log_nonneg (by linarith)) (log_nonneg (by norm_num))
  calc
    _ ≤ ∑ I ∈ V, |term S x I - idealMangoldt I| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ V, log x / log 2 * idealMangoldt I := sum_le_sum fun I _ => termBound S hx I
    _ = log x / log 2 * ∑ I ∈ V, idealMangoldt I := (mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (sum_idealMangoldt_le V (n := n) (fun _ hI => (mem_filter.mp hI).2)) pos).trans_eq
        (ite_eq_right hp).symm

theorem totalError {S : Set (FinitePlace K)} (hS : ContainsPrimeNorms S)
    (x : ℝ) (hx : 2 ≤ x) :
    |(count S x : ℝ) * log x - psiK K x| ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, fiberBound (Module.finrank ℚ K) x n :=
  let err := fun I => term S x I - idealMangoldt I
  have eqWitness : (count S x : ℝ) * log x - psiK K x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ I ∈ fiber K x n, err I :=
    calc
      _ = ∑ I ∈ idealsUpTo K x, err I := by rw [countSum, psiK, ← sum_sub_distrib]
      _ = _ := (sum_fiberwise_of_maps_to (s := idealsUpTo K x) (t := Icc 1 ⌊x⌋₊)
        (g := fun I => Ideal.absNorm I) (fun _ h => absNorm_mem_Icc h) err).symm
  (congrArg (fun y : ℝ => |y|) eqWitness).trans_le ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun n hn => if hp : n.Prime then fiberPrime hS hx hn hp
      else fiberComposite S hx hp))

theorem fromWeighted {S : Set (FinitePlace K)} (hS : ContainsPrimeNorms S)
    (main : Tendsto (fun x => psiK K x / x) atTop (𝓝 1)) :
    Tendsto (PrimeData.normalized (count S)) atTop (𝓝 1) :=
  removeWeights (Module.finrank ℚ K) (Nat.cast_nonneg _) (fun x => count S x)
    (psiK K) main (totalError hS)

end OrdinaryGeometry.PIT
end
end

/- IdealWeights -/
section
open Filter Real Finset NumberField
open Science.HeckeCharacters (idealsUpTo)
open Science.HeckeL Science.Nagell Science.PrimeIdealTheorem
open scoped Classical Topology

noncomputable section
namespace OrdinaryGeometry.PIT

variable (K : Type) [Field K] [NumberField K]

theorem principalSum {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtCoeff (principal (⊤ : Ideal (𝓞 K))) n =
      (psiK K x : ℂ) :=
  let χ := principal (⊤ : Ideal (𝓞 K))
  let C := fun I => χ I * (idealMangoldt I : ℂ)
  have he (I : Ideal (𝓞 K)) (hI : I ∈ idealsUpTo K x) : χ I = 1 :=
    ite_eq_left ⟨(mem_idealsUpTo_iff.mp hI).1,
      (show IsCoprime I (⊤ : Ideal (𝓞 K)) from
        by
          rw [← Ideal.one_eq_top]
          exact isCoprime_one_right)⟩
  calc
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, idealCoeff C n * 1 := by simp only [mul_one, C, χ, mangoldtCoeff]
    _ = ∑ I ∈ idealsUpTo K x, C I * 1 := sum_idealCoeff_mul C (fun _ => 1) hx
    _ = ∑ I ∈ idealsUpTo K x, (idealMangoldt I : ℂ) :=
      sum_congr rfl fun I hI => by simp only [C, he I hI, mul_one, one_mul]
    _ = _ := (Complex.ofReal_sum _ _).symm

theorem weightedLimit {c C : ℝ} (hc : 0 < c)
    (H : ∀ x : ℝ, 2 ≤ x → |psiK K x - x| ≤ C * x * exp (-c * √(log x))) :
    Tendsto (fun x => psiK K x / x) atTop (𝓝 1) :=
  have t : Tendsto (fun x => C * exp (-c * √(log x))) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp
        ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop_of_neg
         (neg_lt_zero.mpr hc))).const_mul C
  have E : Tendsto (fun x => psiK K x / x - 1) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop (2 : ℝ)).mono fun x hx =>
      have xp : 0 < x := by linarith
      calc
        ‖psiK K x / x - 1‖ = |psiK K x - x| / x :=
          by rw [Real.norm_eq_abs, div_sub_one xp.ne', abs_div, abs_of_pos xp]
        _ ≤ _ := div_le_div_of_nonneg_right (H x hx) xp.le
        _ = _ := (div_eq_iff xp.ne').mpr (by ring)) t
  (tendsto_sub_nhds_zero_iff (u := fun x => psiK K x / x) (x := 1)).mp E

end OrdinaryGeometry.PIT
end
end

/- Orbit -/
section
open Set Filter TopologicalSpace
open scoped Topology
noncomputable section
namespace OrdinaryGeometry.Orbit

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]

/-- Orbit maps with both translations extending continuously to the ambient
space. In the application G has its Krull topology and X its Zariski topology. -/
structure Data (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] where
  f : G → X
  continuous : Continuous f
  L : G → X → X
  R : G → X → X
  leftCont (g : G) : Continuous (L g)
  rightCont (g : G) : Continuous (R g)
  left (g h : G) : L g (f h) = f (g * h)
  right (g h : G) : R g (f h) = f (h * g)
  I : X → X
  invCont : Continuous I
  inv (g : G) : I (f g) = f g⁻¹
  basis (U : Set G) : IsOpen U → 1 ∈ U → ∃ N : OpenSubgroup G, (N : Set G) ⊆ U

namespace Data
variable (A : Data G X)

def C (N : OpenSubgroup G) : Set X := closure (A.f '' (N : Set G))

def Minimal (N : OpenSubgroup G) := ∀ M : OpenSubgroup G, M ≤ N → A.C M = A.C N

theorem minimal [NoetherianSpace X] : ∃ N, A.Minimal N :=
  let Z := fun N => (⟨A.C N, isClosed_closure⟩ : Closeds X)
  let ⟨_, ⟨N, e⟩, h⟩ := wellFounded_lt.has_min (Set.range Z) ⟨Z ⊤, ⊤, rfl⟩
  have min (M : OpenSubgroup G) (le : M ≤ N) : Z M = Z N :=
    eq_of_le_of_not_lt (closure_mono (image_mono le))
      (fun lt => h (Z M) ⟨M, rfl⟩ (e ▸ lt))
  ⟨N, fun M le => congrArg (fun z : Closeds X => (z : Set X)) (min M le)⟩

theorem center (N : OpenSubgroup G) : A.f 1 ∈ A.C N :=
  subset_closure (mem_image_of_mem A.f N.one_mem)

variable {N : OpenSubgroup G}

theorem rightStable (N : OpenSubgroup G) {n : G} (hn : n ∈ N) :
    MapsTo (A.R n) (A.C N) (A.C N) :=
  have m : MapsTo (A.R n) (A.f '' (N : Set G)) (A.f '' (N : Set G)) :=
    fun _ ⟨k, hk, eqWitness⟩ => eqWitness ▸ ⟨k * n, N.mul_mem hk hn, (A.right n k).symm⟩
  m.closure (A.rightCont n)

theorem invStable (N : OpenSubgroup G) : MapsTo A.I (A.C N) (A.C N) :=
  have m : MapsTo A.I (A.f '' (N : Set G)) (A.f '' (N : Set G)) :=
    fun _ ⟨k, hk, eqWitness⟩ => eqWitness ▸ ⟨k⁻¹, N.inv_mem hk, (A.inv k).symm⟩
  m.closure A.invCont

theorem invMem {g : G} (hg : A.f g ∈ A.C N) : A.f g⁻¹ ∈ A.C N :=
  (A.inv g) ▸ A.invStable N hg

theorem timesMem {g n : G} (hg : A.f g ∈ A.C N) (hn : n ∈ N) :
    A.f (g * n) ∈ A.C N :=
  (A.right n g) ▸ A.rightStable N hn hg

theorem leftStable {g : G} (hg : A.f g ∈ A.C N) : MapsTo (A.L g) (A.C N) (A.C N) :=
  have m : MapsTo (A.L g) (A.f '' (N : Set G)) (A.C N) :=
    fun _ ⟨k,hk,eqWitness⟩ => eqWitness ▸ (A.left g k).symm ▸ A.timesMem hg hk
  fun _ hx => isClosed_closure.closure_subset (m.closure (A.leftCont g) hx)

def subgroup (N : OpenSubgroup G) : OpenSubgroup G where
  carrier := A.f ⁻¹' A.C N
  one_mem' := A.center N
  mul_mem' := fun {g h} hg hh => show A.f (g * h) ∈ A.C N from
    (A.left g h) ▸ (A.leftStable (g := g) (N := N) hg) (show A.f h ∈ A.C N from hh)
  inv_mem' := fun {g} h => A.invMem (g := g) (N := N) h
  isOpen' := isOpen_iff_mem_nhds.mpr fun g hg =>
    Filter.mem_of_superset ((N.isOpen.preimage (continuous_const_mul g⁻¹)).mem_nhds
      (show g⁻¹ * g ∈ N from (inv_mul_cancel g).symm ▸ N.one_mem))
      fun h hh => (mul_inv_cancel_left g h) ▸ A.timesMem (g := g) (N := N) hg (show g⁻¹ * h ∈ N from hh)

theorem uniqueContinuation (minimal : A.Minimal N) {U : Set G} (op : IsOpen U)
    {g : G} (gu : g ∈ U) (gc : A.f g ∈ A.C N) :
    A.C N ⊆ closure (A.f '' U) :=
  let ⟨M, hM⟩ := A.basis _ (op.preimage (continuous_const_mul g))
    (show g * 1 ∈ U from by simpa using gu)
  have incl : MapsTo (A.L g) (A.f '' ((N ⊓ M : OpenSubgroup G) : Set G)) (A.f '' U) :=
    fun _ ⟨m, hm, eqWitness⟩ => eqWitness ▸ ⟨g * m, hM hm.2, (A.left g m).symm⟩
  have maps : MapsTo (A.L g) (A.C N) (closure (A.f '' U)) :=
    (minimal (N ⊓ M) inf_le_left) ▸
      (show MapsTo (A.L g) (A.C (N ⊓ M)) (closure (A.f '' U)) from incl.closure (A.leftCont g))
  closure_minimal (fun _ ⟨n,hn,eqWitness⟩ =>
    have e : A.L g (A.f (g⁻¹ * n)) = A.f n :=
      (A.left _ _).trans (congrArg A.f (mul_inv_cancel_left g n))
    eqWitness ▸ e ▸ maps (A.timesMem (A.invMem gc) hn)) isClosed_closure

theorem irreducible (minimal : A.Minimal N) : IsIrreducible (A.C N) :=
  ⟨⟨_, A.center N⟩, fun U V u v hu hv =>
    let ⟨_, cx, ux⟩ := hu
    let ⟨_, cy, vy⟩ := hv
    let ⟨_, ug, g, ng, eg⟩ := (mem_closure_iff.mp cx) U u ux
    have incl := A.uniqueContinuation minimal ((u.preimage A.continuous).inter N.isOpen)
      (g := g) ⟨show A.f g ∈ U from eg.symm ▸ ug, ng⟩
      (subset_closure (mem_image_of_mem A.f ng))
    let ⟨_, vh, h, hh, eh⟩ := (mem_closure_iff.mp (incl cy)) V v vy
    ⟨A.f h, subset_closure (mem_image_of_mem A.f hh.2), hh.1, eh.symm ▸ vh⟩⟩

def coset (N : OpenSubgroup G) (g : G) : Set G := {h | g⁻¹ * h ∈ N}

def Separates (N : OpenSubgroup G) : Prop :=
  ∀ g, (A.C N ∩ closure (A.f '' coset N g)).Nonempty → A.f g ∈ A.C N

open scoped Classical in
theorem separateCover [CompactSpace G] (sep : A.Separates N) :
    ∃ B, IsClosed B ∧ Disjoint (A.C N) B ∧ closure (range A.f) ⊆ A.C N ∪ B :=
  have op (g : G) : IsOpen (coset N g) :=
    N.isOpen.preimage (continuous_const_mul g⁻¹)
  have covers : (univ : Set G) ⊆ ⋃ g, coset N g :=
    fun g _ => mem_iUnion.mpr ⟨g, show g⁻¹ * g ∈ N from (inv_mul_cancel g).symm ▸ N.one_mem⟩
  let ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (coset N) op covers
  let J := (t : Set G) ∩ (A.f ⁻¹' A.C N)ᶜ
  let B := ⋃ g ∈ J, closure (A.f '' coset N g)
  have closed : IsClosed B :=
    (t.finite_toSet.inter_of_left _).isClosed_biUnion
      fun _ _ => isClosed_closure
  have dj : Disjoint (A.C N) B :=
    disjoint_left.mpr fun x hx hb =>
      let ⟨g, hg, hy⟩ := mem_iUnion₂.mp hb
      hg.2 (sep g ⟨x,hx,hy⟩)
  have cov : range A.f ⊆ A.C N ∪ B :=
    fun _ ⟨h, e⟩ =>
      let ⟨g, hg, hh⟩ := mem_iUnion₂.mp (ht (mem_univ h))
      e ▸ if good : A.f g ∈ A.C N then
        Or.inl (show A.f h ∈ A.C N from (mul_inv_cancel_left g h) ▸
          A.timesMem good (show g⁻¹ * h ∈ N from hh))
      else
        Or.inr (mem_iUnion₂.mpr ⟨g, ⟨hg,good⟩, subset_closure (mem_image_of_mem A.f hh)⟩)
  ⟨B, closed, dj, closure_minimal cov (isClosed_closure.union closed)⟩

theorem component [CompactSpace G] (minimal : A.Minimal N) (sep : A.Separates N) :
    connectedComponentIn (closure (range A.f)) (A.f 1) = A.C N :=
  let Z := connectedComponentIn (closure (range A.f)) (A.f 1)
  have incl : A.C N ⊆ Z :=
    (A.irreducible minimal).2.isPreconnected.subset_connectedComponentIn
      (A.center N) (closure_mono (image_subset_range _ _))
  let ⟨B, hb, dj, cov⟩ := A.separateCover sep
  have avoid : ¬ (Z ∩ B).Nonempty :=
    fun hz =>
      let ⟨_, _, hc, ht⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
        (A.C N) B isClosed_closure hb ((connectedComponentIn_subset _ _).trans cov)
        ⟨_, incl (A.center N), A.center N⟩ hz
      disjoint_left.mp dj hc ht
  subset_antisymm (fun x hx =>
    (cov (connectedComponentIn_subset _ _ hx)).resolve_right
      (fun h => avoid ⟨x,hx,h⟩)) incl

end Data
end OrdinaryGeometry.Orbit
end
end

/- AffineOrbit -/
section
open Set Filter MvPolynomial
open scoped Topology
noncomputable section
namespace OrdinaryGeometry.Orbit

variable {ι k : Type} [Field k]

abbrev SpecPoly (ι k : Type) [Field k] := PrimeSpectrum (MvPolynomial ι k)

def pt (x : ι → k) : SpecPoly ι k :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

def substitution (u : ι → MvPolynomial ι k) : SpecPoly ι k → SpecPoly ι k :=
  PrimeSpectrum.comap (bind₁ u).toRingHom

theorem continuous_substitution (u : ι → MvPolynomial ι k) : Continuous (substitution u) :=
  PrimeSpectrum.continuous_comap _

theorem substitution_pt (u : ι → MvPolynomial ι k) (x : ι → k) :
    substitution u (pt x) = pt (fun i => eval x (u i)) :=
  PrimeSpectrum.ext (Ideal.ext fun p =>
    show eval x (bind₁ u p) = 0 ↔ eval (fun i => eval x (u i)) p = 0 from
      by simp only [eval, eval₂Hom_bind₁])

def Regular (F : (ι → k) → ι → k) : Prop :=
  ∃ u : ι → MvPolynomial ι k, ∀ x i, eval x (u i) = F x i

theorem pt_closed (x : ι → k) : IsClosed ({pt x} : Set (SpecPoly ι k)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (RingHom.ker_isMaximal_of_surjective (eval x) (fun a => ⟨C a, eval_C a⟩))

theorem closed_point [Finite ι] [IsAlgClosed k] {Z : Set (SpecPoly ι k)}
    (cl : IsClosed Z) (nz : Z.Nonempty) : ∃ x, pt x ∈ Z :=
  let ⟨y, hy⟩ := nz
  let ⟨M, hM, le⟩ := Ideal.exists_le_maximal y.asIdeal y.isPrime.ne_top
  let ⟨x, e⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hM
  have eqWitness : M = (pt x).asIdeal :=
    e.trans (Ideal.ext fun p =>
      show p ∈ vanishingIdeal k {x} ↔ eval x p = 0 from
        by simp only [mem_vanishingIdeal_iff, Set.mem_singleton_iff, forall_eq, aeval_eq_eval])
  have mem : pt x ∈ closure {y} :=
    (PrimeSpectrum.closure_singleton y).symm ▸
      (show pt x ∈ PrimeSpectrum.zeroLocus (y.asIdeal : Set (MvPolynomial ι k))
        from le.trans_eq eqWitness)
  ⟨x, closure_minimal (singleton_subset_iff.mpr hy) cl mem⟩

variable {G : Type}

theorem Regular.extend {F : (ι → k) → ι → k} (h : Regular F)
    {ρ : G → ι → k} {S : Set G} {Z : Set (SpecPoly ι k)} (cl : IsClosed Z)
    (base : ∀ g ∈ S, pt (F (ρ g)) ∈ Z) {x : ι → k}
    (mem : pt x ∈ closure ((pt ∘ ρ) '' S)) : pt (F x) ∈ Z :=
  let ⟨u, h⟩ := h
  have eqWitness (a : ι → k) : substitution u (pt a) = pt (F a) :=
    (substitution_pt u a).trans (congrArg pt (funext (h a)))
  have maps : MapsTo (substitution u) ((pt ∘ ρ) '' S) Z :=
    fun _ ⟨g, hg, e⟩ => e ▸ (eqWitness (ρ g)).symm ▸ base g hg
  (eqWitness x) ▸ cl.closure_subset (maps.closure (continuous_substitution u) mem)

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Polynomial extension of (a,b) ↦ a b⁻¹ g. In coordinates including the
inverse matrix, the three substitutions below are ordinary polynomials. -/
theorem separates_of_ternary [Finite ι] [IsAlgClosed k]
    (A : Data G (SpecPoly ι k)) (ρ : G → ι → k) (chart : A.f = pt ∘ ρ)
    (F : G → (ι → k) → (ι → k) → ι → k)
    (ev : ∀ g a b, F g (ρ a) (ρ b) = ρ (a * b⁻¹ * g))
    (regL : ∀ g y, Regular (fun x => F g x y))
    (regR : ∀ g x, Regular (F g x))
    (regD : ∀ g, Regular (fun x => F g x x))
    (N : OpenSubgroup G) : A.Separates N :=
  fun g meet =>
    let ⟨x, cx, dx⟩ := closed_point (isClosed_closure.inter isClosed_closure) meet
    have cn : pt x ∈ closure ((pt ∘ ρ) '' (N : Set G)) :=
      by simpa only [Data.C, chart] using cx
    have dg : pt x ∈ closure ((pt ∘ ρ) '' Data.coset N g) :=
      by simpa only [chart] using dx
    have diag (a : G) (_ : a ∈ N) : pt (F g (ρ a) (ρ a)) ∈ ({pt (ρ g)} : Set (SpecPoly ι k)) :=
      by simp only [ev, mul_inv_cancel, one_mul, mem_singleton_iff]
    have fixed : pt (F g x x) = pt (ρ g) :=
      (regD g).extend (pt_closed (ρ g)) diag cn
    have main (a : G) (ha : a ∈ N) (b : G) (hb : b ∈ Data.coset N g) :
        pt (F g (ρ a) (ρ b)) ∈ A.C N :=
      have n : b⁻¹ * g ∈ N := by simpa using N.inv_mem (show g⁻¹ * b ∈ N from hb)
      have p : a * b⁻¹ * g ∈ N := (mul_assoc a b⁻¹ g).symm ▸ N.mul_mem ha n
      have e : pt (F g (ρ a) (ρ b)) = A.f (a * b⁻¹ * g) :=
        (congrArg pt (ev g a b)).trans (congrFun chart.symm _)
      e.symm ▸ (subset_closure (mem_image_of_mem A.f p) : A.f (a * b⁻¹ * g) ∈ A.C N)
    have mid (a : G) (ha : a ∈ N) : pt (F g (ρ a) x) ∈ A.C N :=
      (regR g (ρ a)).extend (Z := A.C N) isClosed_closure (main a ha) dg
    have final : pt (F g x x) ∈ A.C N :=
      (regL g x).extend (Z := A.C N) isClosed_closure mid cn
    have eqWitness : pt (F g x x) = A.f g := fixed.trans (congrFun chart.symm _)
    eqWitness ▸ final

/-- Polynomial operations on coordinates for the two copies of a matrix. -/
structure Ternary (ρ : G → ι → k) where
  op : (ι → k) → (ι → k) → (ι → k) → ι → k
  value (a b c : G) : op (ρ a) (ρ b) (ρ c) = ρ (a * b⁻¹ * c)
  polynomial (a b c : (ι → k) → ι → k) :
    Regular a → Regular b → Regular c → Regular (fun x => op (a x) (b x) (c x))

theorem regConst (a : ι → k) : Regular (fun _ => a) :=
  ⟨fun i => C (a i), fun _ _ => eval_C _⟩

theorem regId : Regular (fun a : ι → k => a) := ⟨X, fun _ _ => eval_X _⟩

variable {ρ : G → ι → k}

def liftOp {F : (ι → k) → ι → k} (h : Regular F) : SpecPoly ι k → SpecPoly ι k :=
  substitution h.choose

theorem liftPt {F : (ι → k) → ι → k} (h : Regular F) (x : ι → k) :
    liftOp h (pt x) = pt (F x) :=
  (substitution_pt h.choose x).trans (congrArg pt (funext (h.choose_spec x)))

def Ternary.orbit (T : Ternary ρ) (hc : Continuous (pt ∘ ρ))
    (basis : ∀ U : Set G, IsOpen U → 1 ∈ U → ∃ N : OpenSubgroup G, (N : Set G) ⊆ U) :
    Data G (SpecPoly ι k) where
  f := pt ∘ ρ
  continuous := hc
  L g := liftOp (T.polynomial _ _ _ (regConst (ρ g)) (regConst (ρ 1)) regId)
  R g := liftOp (T.polynomial _ _ _ regId (regConst (ρ 1)) (regConst (ρ g)))
  leftCont _ := continuous_substitution _
  rightCont _ := continuous_substitution _
  left g h := by simp only [Function.comp_apply, liftPt, T.value, inv_one, mul_one]
  right g h := by simp only [Function.comp_apply, liftPt, T.value, inv_one, mul_one]
  I := liftOp (T.polynomial _ _ _ (regConst (ρ 1)) regId (regConst (ρ 1)))
  invCont := continuous_substitution _
  inv g := by simp only [Function.comp_apply, liftPt, T.value, one_mul, mul_one]
  basis := basis

theorem Ternary.separates [Finite ι] [IsAlgClosed k]
    (T : Ternary ρ) (A : Data G (SpecPoly ι k)) (e : A.f = pt ∘ ρ)
    (N : OpenSubgroup G) : A.Separates N :=
  separates_of_ternary A ρ e (fun g x y => T.op x y (ρ g))
    (fun g a b => T.value a b g)
    (fun g y => T.polynomial _ _ _ regId (regConst y) (regConst (ρ g)))
    (fun g x => T.polynomial _ _ _ (regConst x) regId (regConst (ρ g)))
    (fun g => T.polynomial _ _ _ regId regId (regConst (ρ g))) N

theorem pt_continuous [TopologicalSpace k] [IsTopologicalRing k] [T1Space k] :
    Continuous (pt (ι := ι) (k := k)) :=
  continuous_iff_isClosed.mpr fun Z cl =>
    let ⟨s,e⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp cl
    have eqWitness : pt ⁻¹' Z = ⋂ p ∈ s, {x : ι → k | eval x p = 0} :=
      Set.ext fun x => e.symm ▸
        (show pt x ∈ PrimeSpectrum.zeroLocus s ↔ _ from
          ⟨fun h => mem_iInter₂.mpr fun _ hp => h hp,
            fun h p hp => mem_iInter₂.mp h p hp⟩)
    eqWitness.symm ▸ isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

theorem Ternary.componentKernel [Finite ι] [IsAlgClosed k] [CompactSpace G]
    (T : Ternary ρ)
    (hc : Continuous (pt ∘ ρ))
    (basis : ∀ U : Set G, IsOpen U → 1 ∈ U → ∃ N : OpenSubgroup G, (N : Set G) ⊆ U) :
    ∃ H : OpenSubgroup G,
      (H : Set G) = (pt ∘ ρ) ⁻¹' connectedComponentIn (closure (range (pt ∘ ρ))) (pt (ρ 1)) ∧
      ∀ U : Set G, IsOpen U → ∀ g ∈ U, g ∈ H →
        ∀ h ∈ H, pt (ρ h) ∈ closure ((pt ∘ ρ) '' U) :=
  let A := T.orbit hc basis
  let ⟨N, m⟩ := A.minimal
  have eqWitness := A.component m (T.separates A rfl N)
  ⟨A.subgroup N, (congrArg (fun Z => A.f ⁻¹' Z) eqWitness).symm,
    fun _ op _ gu gc _ hh => A.uniqueContinuation m op gu gc hh⟩

end OrdinaryGeometry.Orbit
end
end

/- MatrixOrbit -/
section
open Set MvPolynomial
noncomputable section
namespace OrdinaryGeometry.Orbit

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev Index (ι : Type) := Bool × ι × ι

def coords (M : G →* Matrix ι ι k) (g : G) : Index ι → k :=
  fun i => M (if i.1 then g else g⁻¹) i.2.1 i.2.2

def product {R : Type} [CommRing R] (a b c : Index ι → R) : Index ι → R :=
  fun i => if i.1 then
    ∑ j : ι, (∑ l : ι, a (true, i.2.1, l) * b (false, l, j)) * c (true, j, i.2.2)
  else
    ∑ j : ι, (∑ l : ι, c (false, i.2.1, l) * b (true, l, j)) * a (false, j, i.2.2)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem product_coords (M : G →* Matrix ι ι k) (a b c : G) :
    product (coords M a) (coords M b) (coords M c) = coords M (a * b⁻¹ * c) :=
  funext fun ⟨s,i,j⟩ =>
    by cases s <;> simp [product, coords, mul_inv_rev, map_mul, Matrix.mul_apply, ← mul_assoc]

omit [DecidableEq ι] in
theorem product_regular (a b c : (Index ι → k) → Index ι → k)
    (ha : Regular a) (hb : Regular b) (hc : Regular c) :
    Regular (fun x => product (a x) (b x) (c x)) :=
  let ⟨u, h⟩ := ha
  let ⟨v, e⟩ := hb
  let ⟨w, f⟩ := hc
  ⟨product u v w, fun x ⟨s, i, j⟩ => by cases s <;> simp [product, h, e, f]⟩

def matrixTernary (M : G →* Matrix ι ι k) : Ternary (coords M) :=
  ⟨product, product_coords M, product_regular⟩

/-- The kernel is defined using the geometric Zariski closure. The uniqueness
statement uses all polynomials in the entries and inverse entries. -/
theorem matrix_component [IsAlgClosed k] [CompactSpace G] [TotallyDisconnectedSpace G]
    (M : G →* Matrix ι ι k) (hc : Continuous (pt ∘ coords M)) :
    ∃ H : OpenSubgroup G, (H : Set G) =
        (pt ∘ coords M) ⁻¹' connectedComponentIn (closure (range (pt ∘ coords M)))
          (pt (coords M 1)) ∧
      ∀ U : Set G, IsOpen U → ∀ g ∈ U, g ∈ H →
        ∀ p : MvPolynomial (Index ι) k, (∀ a ∈ U, eval (coords M a) p = 0) →
          ∀ h ∈ H, eval (coords M h) p = 0 :=
  have basis (U : Set G) (op : IsOpen U) (hu : 1 ∈ U) :
      ∃ N : OpenSubgroup G, (N : Set G) ⊆ U :=
    let ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op hu
    ⟨N.toOpenSubgroup, hN⟩
  let ⟨H, e, cont⟩ := (matrixTernary M).componentKernel hc basis
  ⟨H, e, fun U op g gu gh p hp h hh =>
    have inc : (pt ∘ coords M) '' U ⊆ PrimeSpectrum.zeroLocus {p} :=
      fun _ ⟨a, ha, eqWitness⟩ => eqWitness ▸
        (PrimeSpectrum.mem_zeroLocus _ _).mpr (singleton_subset_iff.mpr (hp a ha))
    have mem := closure_minimal inc (PrimeSpectrum.isClosed_zeroLocus _) (cont U op g gu gh h hh)
    mem (Set.mem_singleton p)⟩

end OrdinaryGeometry.Orbit
end
end

/- ComponentField -/
section
open CategoryTheory NumberField AlgebraicGeometry
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F]
variable {A : Over (Base F)} [GrpObj A] {g : ℕ}

namespace TateCoordinates

/-- Continuity of the rational matrix entries with the Krull topology on
the absolute Galois group. The chosen basis is the one at every torsion level. -/
def EntriesContinuous (T : TateCoordinates A g) :=
  ∀ i j, Continuous fun σ => ((T.matrix σ i j : ℤ_[101]) : ℚ_[101])

def geometricMatrix (T : TateCoordinates A g) :
    AutOver F →* Matrix (Fin (2*g)) (Fin (2*g)) GeoScalar :=
  let f := (algebraMap ℚ_[101] GeoScalar).comp (algebraMap ℤ_[101] ℚ_[101])
  f.mapMatrix.toMonoidHom.comp T.matrix

theorem geometricPoint (T : TateCoordinates A g) :
    T.point = Orbit.pt ∘ Orbit.coords T.geometricMatrix := rfl

theorem continuousPoint {T : TateCoordinates A g} (h : T.EntriesContinuous) :
    Continuous T.point :=
  letI : NormedField GeoScalar := spectralNorm.normedField ℚ_[101] GeoScalar
  letI : NormedAlgebra ℚ_[101] GeoScalar := spectralNorm.normedAlgebra ℚ_[101] GeoScalar
  have coord (s : Orbit.Index (Fin (2*g))) :
      Continuous (fun σ => Orbit.coords T.geometricMatrix σ s) :=
    have u : Continuous (fun σ : AutOver F => if s.1 then σ else σ⁻¹) :=
      by cases e : s.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    (continuous_algebraMap ℚ_[101] GeoScalar).comp ((h s.2.1 s.2.2).comp u)
  Orbit.pt_continuous.comp (continuous_pi coord)

def PolynomialContinuation (T : TateCoordinates A g) (H : Set (AutOver F)) : Prop :=
  ∀ U : Set (AutOver F), IsOpen U → ∀ σ ∈ U, σ ∈ H →
    ∀ p : MvPolynomial (Orbit.Index (Fin (2*g))) GeoScalar,
      (∀ a ∈ U, MvPolynomial.eval (Orbit.coords T.geometricMatrix a) p = 0) →
      ∀ h ∈ H, MvPolynomial.eval (Orbit.coords T.geometricMatrix h) p = 0

variable [NumberField F]

theorem openKernel {T : TateCoordinates A g} (h : T.EntriesContinuous) :
    ∃ H : OpenSubgroup (AutOver F), (H : Set (AutOver F)) = T.connectedKernel ∧
      T.PolynomialContinuation H :=
  Orbit.matrix_component T.geometricMatrix (continuousPoint h)

/-- The chosen intermediate field has precisely the geometric component
kernel as its fixing subgroup. No prime cutoff appears in the construction. -/
theorem connectedField {T : TateCoordinates A g} (h : T.EntriesContinuous) :
    ∃ E : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F E ∧
      (E.fixingSubgroup : Set (AutOver F)) = T.connectedKernel ∧
      IsConnectedField E A g ∧ T.PolynomialContinuation E.fixingSubgroup :=
  let ⟨H, e, uniq⟩ := openKernel h
  let D : ClosedSubgroup (AutOver F) := ⟨H.toSubgroup, H.isClosed⟩
  let E := IntermediateField.fixedField D.toSubgroup
  have eqWitness : E.fixingSubgroup = H.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField D
  have carrier : (E.fixingSubgroup : Set (AutOver F)) = (H : Set (AutOver F)) :=
    congrArg (fun J : Subgroup (AutOver F) => (J : Set (AutOver F))) eqWitness
  have fin : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp
    (show IsOpen (E.fixingSubgroup : Set (AutOver F)) from carrier.symm ▸ H.isOpen)
  have cond (σ : AutOver F) : (∀ a : E, σ (E.val a) = E.val a) ↔ σ ∈ T.connectedKernel :=
    have mem : σ ∈ E.fixingSubgroup ↔ σ ∈ T.connectedKernel :=
      Set.ext_iff.mp (carrier.trans e) σ
    Iff.trans ⟨fun f => (E.mem_fixingSubgroup_iff σ).mpr (fun x hx => f ⟨x,hx⟩),
      fun u a => (E.mem_fixingSubgroup_iff σ).mp u a.val a.property⟩ mem
  ⟨E, fin, carrier.trans e, ⟨T, E.val, cond⟩, carrier.symm ▸ uniq⟩

end TateCoordinates

end OrdinaryGeometry
end
end

/- Asymptotic -/
section
open Filter Real NumberField OrdinaryReduction CategoryTheory
open Science.HeckeL Science.PrimeIdealTheorem
open scoped Classical Topology

noncomputable section
namespace OrdinaryGeometry

namespace PIT

theorem weighted (K : Type) [Field K] [NumberField K] :
    Tendsto (fun x => psiK K x / x) atTop (𝓝 1) :=
  let ⟨c, C, hc, h⟩ := sum_mangoldtCoeff (q := (⊤ : Ideal (𝓞 K))) top_ne_bot
    (isRayClassCharacter_principal (⊤ : Ideal (𝓞 K)))
  weightedLimit K (C := C) hc (fun x hx =>
    have e := principalSum K (x := x) (le_trans zero_le_two hx)
    by simpa only [e, ite_true, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] using h x hx)

end PIT

theorem primeIdealAsymptotic : PrimeIdealAsymptotic :=
  fun K _ _ => PIT.fromWeighted (S := Set.univ) (fun v _ => Set.mem_univ v) (PIT.weighted K)

theorem primeNormAsymptotic (K : Type) [Field K] [NumberField K] :
    Tendsto (PrimeData.normalized (count (primeNorms K))) atTop (𝓝 1) :=
  PIT.fromWeighted (S := primeNorms K) (fun _ hv => hv) (PIT.weighted K)

theorem RetainedInput.density {K : Type} [Field K] [NumberField K] {g : ℕ}
    {S : Set (FinitePlace K)} (D : RetainedInput K g S) (hg : 0 < g) :
    NaturalOne S ∧ NumberField.Set.HasDirichletDensity S 1 :=
  have n := D.natural hg (primeNormAsymptotic K) (primeIdealAsymptotic K)
  ⟨n, dirichletPassage K S n⟩

def RetainedConstruction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 0 < d →
    ∀ (B : Over (Base K)) [GrpObj B], Abelian d B →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
        (_ : FiniteDimensional K E),
        IsConnectedField E B d ∧
        Nonempty (RetainedInput E d (goodOrdinary (L := E) d B))

theorem connected_of_retained (supply : RetainedConstruction) : ConnectedDensityOne :=
  fun K _ _ d hd B _ hb =>
    let ⟨E, fieldE, numE, algE, finE, conn, ⟨D⟩⟩ := supply K d hd B hb
    letI : Field E := fieldE
    letI : NumberField E := numE
    letI : Algebra K E := algE
    ⟨E, fieldE, numE, algE, finE, conn, D.density hd⟩

theorem connected_of_construction (supply : ConnectedConstruction) : ConnectedDensityOne :=
  connected_of_construction_pit supply primeIdealAsymptotic

end OrdinaryGeometry
end
end

/- Residues -/
section
open Finset
open scoped Classical
noncomputable section
namespace OrdinaryReduction.Residues

variable {ι κ : Type} [Field κ] {p : ℕ}

def remove (z : ι → κ) (T : Finset ι) (i : ι) : κ :=
  ∏ j ∈ T, (1 - z i / z j)

/-- Multiplication by a linear factor removes one allowed degree. This
version counts repeated nonzero residues with multiplicity. -/
theorem remove_identity (z : ι → κ) (S : Finset ι)
    (hz : ∀ k : ℕ, 1 ≤ k → k ≤ S.card → ∑ i ∈ S, z i ^ k = 0)
    (T : Finset ι) : ∀ k : ℕ, k + T.card ≤ S.card →
    ∑ i ∈ S, z i ^ k * remove z T i = ∑ i ∈ S, z i ^ k :=
  Finset.induction_on T (motive := fun U => ∀ k : ℕ, k + U.card ≤ S.card →
    ∑ i ∈ S, z i ^ k * remove z U i = ∑ i ∈ S, z i ^ k)
    (fun _ _ => by simp [remove]) fun a U ha ih k hk =>
      have le : k+1 + U.card ≤ S.card :=
        by simpa only [card_insert_of_notMem ha, add_right_comm k 1, add_assoc] using hk
      have nk := ih k (le_trans (Nat.add_le_add_right (Nat.le_succ k) _) le)
      have sk := ih (k+1) le
      have zero := hz (k+1) (Nat.succ_pos _) ((Nat.le_add_right _ _).trans le)
      have expand (i : ι) :
          z i ^ k * remove z (insert a U) i =
            z i ^ k * remove z U i - z i ^ (k+1) * remove z U i / z a :=
        by
          simp only [remove, prod_insert ha, pow_succ, div_eq_mul_inv]
          ring
      calc
        _ = ∑ i ∈ S, (z i ^ k * remove z U i - z i ^ (k+1) * remove z U i / z a) :=
          sum_congr rfl fun i _ => expand i
        _ = _ := by rw [sum_sub_distrib, ← sum_div, nk, sk, zero, zero_div, sub_zero]

theorem power_witness [CharP κ p] (z : ι → κ) {S : Finset ι}
    (hne : S.Nonempty) (lt : S.card < p) (nz : ∀ i ∈ S, z i ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ S.card ∧ ∑ i ∈ S, z i ^ k ≠ 0 :=
  Classical.byContradiction fun h =>
    have zero (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ S.card) : ∑ i ∈ S, z i ^ k = 0 :=
      Classical.byContradiction fun bad => h ⟨k, lo, hi, bad⟩
    have kill (i : ι) (hi : i ∈ S) : remove z S i = 0 :=
      prod_eq_zero hi (sub_eq_zero.mpr (div_self (nz i hi)).symm)
    have sum : (S.card : κ) = 0 :=
      calc
        _ = ∑ i ∈ S, z i ^ 0 := by simp
        _ = ∑ i ∈ S, z i ^ 0 * remove z S i :=
          (remove_identity z S zero S 0 (by simp)).symm
        _ = _ := sum_eq_zero fun i hi => by rw [kill i hi, mul_zero]
    (not_le_of_gt lt) (Nat.le_of_dvd (card_pos.mpr hne)
      ((CharP.cast_eq_zero_iff κ p _).mp sum))

theorem even_witness [CharP κ p] (z : ι → κ) {S : Finset ι}
    (hne : S.Nonempty) (two : S.card ≤ 2) (lt : 2 < p)
    (nz : ∀ i ∈ S, z i ≠ 0) (zero : ∑ i ∈ S, z i ^ 1 = 0)
    {k : ℕ} (even : 2 ∣ k) : ∑ i ∈ S, z i ^ k ≠ 0 :=
  have pos := card_pos.mpr hne
  have ne : S.card ≠ 1 :=
    fun e =>
      let ⟨i, hi⟩ := card_eq_one.mp e
      nz i (hi.symm ▸ mem_singleton_self i) (by simpa only [hi, sum_singleton, pow_one] using zero)
  have size : S.card = 2 := by omega
  let ⟨a, b, ab, eqWitness⟩ := card_eq_two.mp size
  have n : z a ≠ 0 := nz a (eqWitness.symm ▸ mem_insert_self a {b})
  have sum : z a + z b = 0 := by simpa [eqWitness,ab] using zero
  have neg : z b = -z a := eq_neg_of_add_eq_zero_right sum
  have odd : (2 : κ) ≠ 0 :=
    fun eq2 =>
      have dvd := (CharP.cast_eq_zero_iff κ p 2).mp (by simpa using eq2)
      (not_le_of_gt lt) (Nat.le_of_dvd (by decide) dvd)
  have e : ∑ i ∈ S, z i ^ k = 2 * z a ^ k :=
    by simp [eqWitness, ab, neg, (even_iff_two_dvd.mpr even).neg_pow, two_mul]
  e.trans_ne (mul_ne_zero odd (pow_ne_zero _ n))

end OrdinaryReduction.Residues
end
end

/- Intermediate -/
section
open Finset
open scoped Classical
noncomputable section
namespace OrdinaryReduction.Residues

variable {ι R κ : Type} [Fintype ι] [CommRing R] [IsDomain R] [Field κ]

/-- The nonzero roots modulo the maximal ideal and the complementary
partners are disjoint. No choice of a polarization is needed here. -/
structure Packet (ι R κ : Type) [Fintype ι] [CommRing R] [Field κ] where
  r : R →+* κ
  a : ι → R
  p : R
  prime_ne : p ≠ 0
  residue : r p = 0
  opp : Equiv.Perm ι
  pair (i : ι) : a i * a (opp i) = p
  total (x y : R) : x ∣ y ∨ y ∣ x

namespace Packet
variable (D : Packet ι R κ)

def U := univ.filter (fun i => D.r (D.a i) ≠ 0)
def W := univ.filter (fun i => D.r (D.a (D.opp i)) ≠ 0)
def middle := univ \ (D.U ∪ D.W)

omit [IsDomain R] in
theorem memU {i : ι} : i ∈ D.U ↔ D.r (D.a i) ≠ 0 :=
  mem_filter.trans (and_iff_right (mem_univ i))

omit [IsDomain R] in
theorem memW {i : ι} : i ∈ D.W ↔ D.opp i ∈ D.U :=
  (mem_filter.trans (and_iff_right (mem_univ i))).trans D.memU.symm

omit [IsDomain R] in
theorem disjoint : Disjoint D.U D.W :=
  disjoint_left.mpr fun i hu hw =>
    have e : D.r (D.a i) * D.r (D.a (D.opp i)) = 0 :=
      (map_mul D.r _ _).symm.trans ((congrArg D.r (D.pair i)).trans D.residue)
    mul_ne_zero (D.memU.mp hu) (D.memU.mp (D.memW.mp hw)) e

omit [IsDomain R] in
theorem cardW : D.W.card = D.U.card :=
  have eqWitness : D.W = D.U.image D.opp.symm :=
    Finset.ext fun i => D.memW.trans
      ⟨fun h => mem_image.mpr ⟨D.opp i, h, D.opp.symm_apply_apply i⟩,
       fun h =>
        let ⟨j,hj,e⟩ := mem_image.mp h
        e ▸ (D.opp.apply_symm_apply j).symm ▸ hj⟩
  (congrArg Finset.card eqWitness).trans (card_image_of_injective _ D.opp.symm.injective)

omit [IsDomain R] in
theorem cardMiddle : D.middle.card + 2 * D.U.card = Fintype.card ι :=
  have h : (D.U ∪ D.W).card = 2 * D.U.card :=
    (card_union_of_disjoint D.disjoint).trans (by rw [D.cardW, two_mul])
  by rw [← h, middle, card_sdiff_add_card_eq_card (subset_univ _), card_univ]

omit [IsDomain R] in
/-- Choose a nonunit root dividing every nonunit root. -/
theorem least (S : Finset ι) : S.Nonempty → ∃ j ∈ S, ∀ i ∈ S, D.a j ∣ D.a i :=
  Finset.induction_on S (motive := fun T => T.Nonempty → ∃ j ∈ T, ∀ i ∈ T, D.a j ∣ D.a i)
    (fun h => (not_nonempty_empty h).elim) fun i T _ ih _ =>
      if hn : T.Nonempty then
        let ⟨j,hj,div⟩ := ih hn
        Or.elim (D.total (D.a i) (D.a j))
          (fun h => ⟨i, mem_insert_self _ _, fun k hk =>
            (mem_insert.mp hk).elim (fun e => e.symm ▸ dvd_refl _) (fun m => h.trans (div k m))⟩)
          (fun h => ⟨j, mem_insert_of_mem hj, fun k hk =>
            (mem_insert.mp hk).elim (fun e => e.symm ▸ h) (div k)⟩)
      else ⟨i, mem_insert_self _ _, fun k hk =>
        (mem_insert.mp hk).elim (fun e => e.symm ▸ dvd_refl _) (fun m => (hn ⟨k,m⟩).elim)⟩

omit [IsDomain R] in
theorem nonzero (i : ι) : D.a i ≠ 0 :=
  fun e => D.prime_ne ((D.pair i).symm.trans (by rw [e, zero_mul]))

theorem normalized (h : D.middle.Nonempty) :
    ∃ j : ι, j ∉ D.U ∧ j ∉ D.W ∧ ∀ i ∉ D.U, D.a j ∣ D.a i :=
  let ⟨i,hi⟩ := h
  have off : i ∉ D.U ∪ D.W := (mem_sdiff.mp hi).2
  have ne : (univ \ D.U).Nonempty :=
    ⟨i, mem_sdiff.mpr ⟨mem_univ _, fun u => off (mem_union_left _ u)⟩⟩
  let ⟨j, hj, hjmin⟩ := D.least _ ne
  have div (k : ι) (hk : k ∉ D.U) : D.a j ∣ D.a k :=
    hjmin k (mem_sdiff.mpr ⟨mem_univ _, hk⟩)
  let ⟨w, hw⟩ := div i (fun u => off (mem_union_left _ u))
  have eqWitness : D.a (D.opp j) = w * D.a (D.opp i) :=
    mul_left_cancel₀ (D.nonzero j)
      ((D.pair j).trans ((D.pair i).symm.trans (by rw [hw, mul_assoc])))
  have zero : D.r (D.a (D.opp i)) = 0 := Classical.byContradiction
    fun e => off (mem_union_right _ (D.memW.mpr (D.memU.mpr e)))
  ⟨j, (mem_sdiff.mp hj).2, fun u =>
    D.memU.mp (D.memW.mp u) (by rw [eqWitness, map_mul, zero, mul_zero]), div⟩

def families := (univ : Finset ι).powersetCard (D.U.card + 1)

omit [IsDomain R] in
theorem excess {I : Finset ι} (hI : I ∈ D.families) : ∃ i ∈ I, i ∉ D.U :=
  exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_eq (Nat.lt_succ_self _) (mem_powersetCard.mp hI).2.symm)

omit [IsDomain R] in
theorem scaledProducts {j : ι} (div : ∀ i ∉ D.U, D.a j ∣ D.a i) :
    ∃ b : Finset ι → R, ∀ I ∈ D.families, (∏ i ∈ I, D.a i) = D.a j * b I :=
  have choose (I : Finset ι) : ∃ w : R, I ∈ D.families → (∏ i ∈ I, D.a i) = D.a j * w :=
    if h : I ∈ D.families then
      let ⟨i, hi, hu⟩ := D.excess h
      let ⟨z, hz⟩ := div i hu
      ⟨z * ∏ m ∈ I.erase i, D.a m, fun _ =>
        by rw [← I.mul_prod_erase D.a hi, hz, mul_assoc]⟩
    else ⟨0, fun hi => (h hi).elim⟩
  ⟨fun I => (choose I).choose, fun I => (choose I).choose_spec⟩

def leading (b : Finset ι → R) := D.families.filter fun I => D.r (b I) ≠ 0

variable {j : ι} {b : Finset ι → R}

theorem leading_nonempty (hj : j ∉ D.U)
    (hb : ∀ I ∈ D.families, (∏ i ∈ I, D.a i) = D.a j * b I) : (D.leading b).Nonempty :=
  have h : insert j D.U ∈ D.families :=
    mem_powersetCard.mpr ⟨subset_univ _, card_insert_of_notMem hj⟩
  have eqWitness : b (insert j D.U) = ∏ i ∈ D.U, D.a i :=
    mul_left_cancel₀ (D.nonzero j) ((hb _ h).symm.trans (prod_insert hj))
  have ne : ∏ i ∈ D.U, D.r (D.a i) ≠ 0 := prod_ne_zero_iff.mpr fun _ hi => D.memU.mp hi
  ⟨_, mem_filter.mpr ⟨h, by simpa only [eqWitness, map_prod] using ne⟩⟩

theorem leading_small (hj : j ∉ D.W) (div : ∀ i ∉ D.U, D.a j ∣ D.a i)
    (hb : ∀ I ∈ D.families, (∏ i ∈ I, D.a i) = D.a j * b I) :
    (D.leading b).card ≤ D.middle.card :=
  have sub : D.leading b ⊆ D.middle.image (fun i => insert i D.U) :=
    fun I hI =>
      let ⟨h, nz⟩ := mem_filter.mp hI
      let ⟨i, hi, hu⟩ := D.excess h
      let ⟨z, hz⟩ := div i hu
      have prod : b I = z * ∏ m ∈ I.erase i, D.a m :=
        mul_left_cancel₀ (D.nonzero j) ((hb I h).symm.trans
          (by rw [← I.mul_prod_erase D.a hi, hz, mul_assoc]))
      have nz' : D.r z * ∏ m ∈ I.erase i, D.r (D.a m) ≠ 0 :=
        by simpa only [prod, map_mul, map_prod] using nz
      have inside : I.erase i ⊆ D.U :=
        fun _ hm => D.memU.mpr ((prod_ne_zero_iff.mp (right_ne_zero_of_mul nz')) _ hm)
      have rest : I.erase i = D.U :=
        eq_of_subset_of_card_le inside (by rw [card_erase_of_mem hi, (mem_powersetCard.mp h).2,
          Nat.add_sub_cancel])
      have nw : i ∉ D.W :=
        fun w =>
          have e : D.a (D.opp j) = z * D.a (D.opp i) :=
            mul_left_cancel₀ (D.nonzero j)
              ((D.pair j).trans ((D.pair i).symm.trans (by rw [hz, mul_assoc])))
          have nn := mul_ne_zero (left_ne_zero_of_mul nz') (D.memU.mp (D.memW.mp w))
          hj (D.memW.mpr (D.memU.mpr (by simpa only [e, map_mul] using nn)))
      mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, fun hh => (mem_union.mp hh).elim hu nw⟩,
        (congrArg (insert i) rest.symm).trans (insert_erase hi)⟩
  (card_le_card sub).trans card_image_le

theorem power_zero (hj : j ∉ D.W)
    (hb : ∀ I ∈ D.families, (∏ i ∈ I, D.a i) = D.a j * b I)
    {k : ℕ} (hk : 0 < k)
    (hdiv : D.p ^ k ∣ ∑ I ∈ D.families, ∏ i ∈ I, D.a i ^ k) :
    ∑ I ∈ D.leading b, D.r (b I) ^ k = 0 :=
  let ⟨w, hw⟩ := hdiv
  have eqWitness : ∑ I ∈ D.families, b I ^ k = D.a (D.opp j) ^ k * w :=
    mul_left_cancel₀ (pow_ne_zero k (D.nonzero j)) (calc
      _ = ∑ I ∈ D.families, D.a j ^ k * b I ^ k := mul_sum _ _ _
      _ = ∑ I ∈ D.families, ∏ i ∈ I, D.a i ^ k :=
        sum_congr rfl fun I hI => by rw [← mul_pow, ← hb I hI, prod_pow]
      _ = _ := hw
      _ = _ := by rw [← D.pair j, mul_pow, mul_assoc])
  have zero : D.r (D.a (D.opp j)) = 0 :=
    Classical.byContradiction fun h => hj (D.memW.mpr (D.memU.mpr h))
  have miss (I : Finset ι) (hI : I ∈ D.families) (no : I ∉ D.leading b) :
      D.r (b I) ^ k = 0 :=
    have e : D.r (b I) = 0 :=
      Classical.byContradiction fun neq => no (mem_filter.mpr ⟨hI, neq⟩)
    (congrArg (· ^ k) e).trans (zero_pow hk.ne')
  calc
    _ = ∑ I ∈ D.families, D.r (b I) ^ k := sum_subset (filter_subset _ _) miss
    _ = _ := by simpa only [map_sum, map_pow, map_mul, zero, zero_pow hk.ne', zero_mul]
      using congrArg D.r eqWitness

def divisible (k : ℕ) := D.p ^ k ∣ ∑ I ∈ D.families, ∏ i ∈ I, D.a i ^ k

/-- Only the intermediate roots can contribute after normalizing the
first exterior power above the unit count. -/
theorem leading_residues (h : D.middle.Nonempty) :
    ∃ (S : Finset (Finset ι)) (z : Finset ι → κ),
      S.Nonempty ∧ S.card ≤ D.middle.card ∧ (∀ I ∈ S, z I ≠ 0) ∧
      ∀ k : ℕ, 0 < k → D.divisible k → ∑ I ∈ S, z I ^ k = 0 :=
  let ⟨_,hu,hw,div⟩ := D.normalized h
  let ⟨b,hb⟩ := D.scaledProducts div
  ⟨D.leading b, fun I => D.r (b I), D.leading_nonempty hu hb,
    D.leading_small hw div hb, fun _ hi => (mem_filter.mp hi).2,
    fun _ hk hd => D.power_zero hw hb hk hd⟩

theorem detect {p : ℕ} [CharP κ p] (h : D.middle.Nonempty)
    (lt : D.middle.card < p) (h1 : D.divisible 1) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ D.middle.card ∧ ¬ D.divisible k :=
  let ⟨_,z,ne,le,nz,e⟩ := D.leading_residues h
  let ⟨k,lo,hi,bad⟩ := power_witness z ne (lt_of_le_of_lt le lt) nz
  have fail : ¬ D.divisible k := fun hd => bad (e k lo hd)
  have diff : k ≠ 1 := fun eqWitness => fail (eqWitness.symm ▸ h1)
  ⟨k, by omega, hi.trans le, fail⟩

theorem detect_even {p : ℕ} [CharP κ p] (two : D.middle.card = 2)
    (lt : 2 < p) (h1 : D.divisible 1) (k : ℕ) (hk : 0 < k) (even : 2 ∣ k) :
    ¬ D.divisible k :=
  let ⟨_,z,ne,le,nz,e⟩ := D.leading_residues (card_pos.mp (by omega))
  fun hd => even_witness z ne (le.trans_eq two) lt nz (e 1 one_pos h1) even (e k hk hd)

end Packet

end OrdinaryReduction.Residues
end
end

/- Lift -/
section
open Finset
open scoped Classical
noncomputable section
namespace OrdinaryReduction.TraceData
open Residues

variable {V : Type} (A : TraceData V) {g : ℕ} {v : V}

/-- Frobenius data in a valuation domain with residue characteristic p.
The integer coefficient is an equality before reduction. -/
structure Lift (g : ℕ) (v : V) where
  R : Type
  κ : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [field : Field κ]
  [charP : CharP κ (A.prime v)]
  D : Packet (Fin (2*g)) R κ
  prime : D.p = (A.prime v : R)
  rank : D.U.card = A.rank v
  coefficient (h k : ℕ) : 1 ≤ h → h ≤ g → 1 ≤ k →
    (A.numerator h k v : R) = ∑ I ∈ univ.powersetCard h, ∏ i ∈ I, D.a i ^ k

attribute [local instance] Lift.ring Lift.dom Lift.field Lift.charP

namespace Lift
variable {A} (L : A.Lift g v)

def reduced : A.Reduction g v where
  κ := L.κ
  root i := L.D.r (L.D.a i)
  units := L.D.U
  support _ := L.D.memU
  card := L.rank
  coefficient h k lo hi hk :=
    by simpa only [map_intCast, map_sum, map_prod, map_pow] using
      congrArg L.D.r (L.coefficient h k lo hi hk)

theorem card : L.D.middle.card + 2 * A.rank v = 2*g :=
  by simpa only [L.rank, Fintype.card_fin] using L.D.cardMiddle

include L in
theorem bound : A.rank v ≤ g :=
  have := L.card
  by omega

theorem divisible {k : ℕ} (lt : A.rank v < g) (hk : 0 < k)
    (h : v ∈ A.integral (A.rank v + 1) k) : L.D.divisible k :=
  let ⟨z,hz⟩ := h
  have eqWitness := L.coefficient (A.rank v + 1) k (Nat.succ_pos _) lt hk
  have he : (A.numerator (A.rank v + 1) k v : L.R) =
      L.D.p ^ k * (z : L.R) :=
    by simpa only [L.prime, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → L.R) hz
  ⟨(z : L.R), by simpa only [Packet.families, L.rank] using eqWitness.symm.trans he⟩

theorem first (lt : A.rank v < g) : L.D.divisible 1 :=
  L.divisible lt one_pos (L.reduced.low (Nat.lt_succ_self _) lt)

include L in
theorem pair (big : 2*g < A.prime v) (k : ℕ) (e : A.rank v + 1 = g)
    (lo : 2 ≤ k) (even : 2 ∣ k) : v ∉ A.integral g k :=
  have lt : A.rank v < g := by omega
  have two : L.D.middle.card = 2 :=
    have := L.card
    by omega
  have pos : 0 < k := by omega
  fun hd =>
    have h : v ∈ A.integral (A.rank v + 1) k := e.symm ▸ hd
    L.D.detect_even (p := A.prime v) two (by omega) (L.first lt) k pos even
      (L.divisible lt pos h)

include L in
theorem witness (big : 2*g < A.prime v) (e : A.rank v + 1 < g) :
    ∃ k, 2 ≤ k ∧ k ≤ 2*g ∧ v ∉ A.integral (A.rank v + 1) k :=
  have lt : A.rank v < g := by omega
  have := L.card
  have le : L.D.middle.card ≤ 2*g := by omega
  let ⟨k,lo,hi,no⟩ := L.D.detect (card_pos.mp (by omega)) (le.trans_lt big) (L.first lt)
  ⟨k, lo, hi.trans le, fun hd => no (L.divisible lt (by omega) hd)⟩

end Lift

/-- The uniform witness bound is linear in g. The proof does not require
the isocrystal decomposition or a simplicity hypothesis on the fibre. -/
def localOfLifts (L : ∀ v, A.Lift g v) (large : ∀ v, 2*g < A.prime v) : A.LocalInput g (2*g) where
  roots v := (L v).reduced
  bound v := (L v).bound
  pair v := (L v).pair (large v)
  newton v := (L v).witness (large v)

end OrdinaryReduction.TraceData
end
end

/- Above -/
section
open IsLocalRing
noncomputable section
namespace OrdinaryReduction.Residues

/-- A single valuation above p on the complex field, containing all
algebraic integers. Only the valuation domain and its residue map are used. -/
structure Above (p : ℕ) where
  V : ValuationSubring ℂ
  integral (z : ℂ) : IsIntegral ℤ z → z ∈ V
  char : CharP (ResidueField V) p

theorem above_exists {p : ℕ} (hp : p.Prime) : Nonempty (Above p) :=
  let A := integralClosure ℤ ℂ
  let P := Ideal.span {(p : ℤ)}
  letI : P.IsPrime := (Ideal.span_singleton_prime
    (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have incl : RingHom.ker (algebraMap ℤ A) ≤ P :=
    fun x hx =>
      have e : x = 0 := (algebraMap ℤ A).injective_int
        ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      e.symm ▸ P.zero_mem
  let ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := A) P incl
  have pm : (p : A) ∈ Q :=
    have mem : (p : ℤ) ∈ Q.under ℤ := e.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    have h : algebraMap ℤ A (p : ℤ) ∈ Q := mem
    by simpa using h
  let ⟨B,hB,h⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) Q hQ.ne_top
  have vb : B.toSubring.subtype (p : B) ∈ B.nonunits :=
    h ⟨(p : A), pm, (map_natCast A.toSubring.subtype p).trans (map_natCast B.toSubring.subtype p).symm⟩
  have zero := (residue_eq_zero_iff (p : B)).mpr
    (ValuationSubring.coe_mem_nonunits_iff.mp vb)
  have char : CharP (ResidueField B) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr ((map_natCast (residue B) p).symm.trans zero)
  ⟨⟨B, fun _ hz => hB ((mem_integralClosure_iff ℤ ℂ).mpr hz), char⟩⟩

variable {ι : Type} [Fintype ι] {p : ℕ}

def Above.packet (V : Above p) (hp : p.Prime) (a : ι → ℂ) (ha : ∀ i, IsIntegral ℤ (a i))
    (opp : Equiv.Perm ι) (recip : ∀ i, a i * a (opp i) = p) :
    Packet ι V.V (ResidueField V.V) where
  r := residue V.V
  a i := ⟨a i, V.integral _ (ha i)⟩
  p := p
  prime_ne := Nat.cast_ne_zero.mpr hp.ne_zero
  residue :=
    letI := V.char
    (map_natCast _ _).trans (CharP.cast_eq_zero _ _)
  opp := opp
  pair i := Subtype.ext ((recip i).trans (map_natCast V.V.toSubring.subtype p).symm)
  total := ValuationRing.dvd_total

/-- Interpret the complex exterior sums in the chosen valuation ring. -/
def Above.toLift {V : Type} {A : TraceData V} {v : V} {g : ℕ}
    (W : Above (A.prime v)) (hp : (A.prime v).Prime)
    (a : Fin (2*g) → ℂ) (ha : ∀ i, IsIntegral ℤ (a i))
    (opp : Equiv.Perm (Fin (2*g))) (recip : ∀ i, a i * a (opp i) = A.prime v)
    (rank : (W.packet hp a ha opp recip).U.card = A.rank v)
    (coef : ∀ h k : ℕ, 1 ≤ h → h ≤ g → 1 ≤ k →
      (A.numerator h k v : ℂ) = ∑ I ∈ Finset.univ.powersetCard h, ∏ i ∈ I, a i ^ k) :
    A.Lift g v where
  R := W.V
  κ := ResidueField W.V
  charP := W.char
  D := W.packet hp a ha opp recip
  prime := rfl
  rank := rank
  coefficient h k lo hi hk :=
    W.V.toSubring.subtype_injective
      (by simpa only [map_intCast, map_sum, map_prod, map_pow] using! coef h k lo hi hk)

end OrdinaryReduction.Residues
end
end

/- WeilPolynomials -/
section
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace OrdinaryReduction.WeilData

variable {ι : Type} [Fintype ι]

open MvPolynomial MvPolynomial.symmetricSubalgebra in
def exterior (ι : Type) [Fintype ι] (h k : ℕ) : symmetricSubalgebra ι ℤ :=
  ⟨∑ s ∈ univ.powersetCard h, ∏ i ∈ s, (MvPolynomial.X i)^k, fun e =>
    calc
      _ = ∑ s ∈ univ.powersetCard h, ∏ i ∈ s, (MvPolynomial.X (e i) : MvPolynomial ι ℤ)^k :=
        by simp only [map_sum, map_prod, map_pow, rename_X]
      _ = ∑ s ∈ (univ.map e.toEmbedding).powersetCard h, ∏ i ∈ s, (MvPolynomial.X i)^k :=
        by
          rw [powersetCard_map, sum_map]
          exact sum_congr rfl fun s _ => (Finset.prod_map s e.toEmbedding
            (fun i => (MvPolynomial.X i : MvPolynomial ι ℤ) ^ k)).symm
      _ = _ := by rw [map_univ_equiv]⟩

open MvPolynomial.symmetricSubalgebra in
theorem integerExterior {P : ℤ[X]} (hm : P.Monic) (a : ι → ℂ)
    (roots : univ.val.map a = P.aroots ℂ) (h k : ℕ) :
    ∃ c : ℤ, (c : ℂ) = ∑ s ∈ univ.powersetCard h, ∏ i ∈ s, a i ^ k :=
  have t := aevalMultiset_map_aroots_mem_range_algebraMap (A := ℂ) (q := P)
    (p := exterior ι h k) (IsAlgClosed.splits _)
  have he : aevalMultiset ι ℤ (univ.val.map a) (exterior ι h k) ∈
      Set.range (algebraMap ℤ ℂ) :=
    by simpa [hm.leadingCoeff, roots] using t
  let ⟨c, hc⟩ := he
  ⟨c, by simpa [aevalMultiset_map, exterior, MvPolynomial.aeval_X] using hc⟩

theorem conjRoots (P : ℤ[X]) : (P.aroots ℂ).map (starRingEnd ℂ) = P.aroots ℂ :=
  have e : (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ :=
    RingHom.ext fun n => by simp
  by rw [aroots_def, ← (IsAlgClosed.splits _).roots_map, Polynomial.map_map, e]

def paired {m : Multiset ℂ} (e : m.map (starRingEnd ℂ) = m) : Equiv.Perm m.ToType :=
  let f (z : m.ToType) : m.ToType :=
    have cnt : m.count (conj z.1) = m.count z.1 :=
      (congrArg (fun S : Multiset ℂ => S.count (conj z.1)) e.symm).trans
        (Multiset.count_map_eq_count (starRingEnd ℂ) m (starRingEnd ℂ).injective.injOn
          z.1 Multiset.coe_mem)
    ⟨conj z.1, z.2.val, z.2.isLt.trans_eq cnt.symm⟩
  have inv : Function.Involutive f :=
    fun z => m.coeEmbedding.injective (Prod.ext (star_star z.1) rfl)
  ⟨f, f, inv, inv⟩

/-- Index the complex roots of the integral Frobenius polynomial, keeping
multiplicities. Complex conjugation pairs them even at repeated real roots. -/
theorem enumerate {P : ℤ[X]} {g p : ℕ} (hm : P.Monic) (deg : P.natDegree = 2*g)
    (weil : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p) :
    ∃ (a : Fin (2*g) → ℂ) (opp : Equiv.Perm (Fin (2*g))),
      univ.val.map a = P.aroots ℂ ∧ (∀ i, IsIntegral ℤ (a i)) ∧
      (∀ i, a i * a (opp i) = p) ∧ (∀ i, ‖a i‖ ^ 2 = p) :=
  let m := P.aroots ℂ
  have card : m.card = 2*g :=
    (IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))).natDegree_eq_card_roots.symm.trans
      ((hm.natDegree_map _).trans deg)
  let e : Fin (2*g) ≃ m.ToType := Fintype.equivOfCardEq
    ((Fintype.card_fin _).trans ((Multiset.card_coe m).trans card).symm)
  let a := fun i => (e i).fst
  let c := paired (conjRoots P)
  let opp := e.trans (c.trans e.symm)
  have hc (i) : a (opp i) = conj (a i) :=
    congrArg (fun z : m.ToType => z.fst) (e.apply_symm_apply (c (e i)))
  have he (i) : aeval (a i) P = 0 := (mem_aroots.mp (Multiset.coe_mem (x := e i))).2
  have eqWitness : univ.val.map a = P.aroots ℂ :=
    calc
      _ = (univ.map e.toEmbedding).val.map (fun x : m.ToType => x.fst) :=
        by
          simp only [Finset.map_val, Multiset.map_map]
          rfl
      _ = _ := by rw [map_univ_equiv, Multiset.map_univ_coe]
  have hw (i) := weil (a i) (he i)
  ⟨a, opp, eqWitness, fun i => ⟨P, hm, he i⟩, fun i =>
    by rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, Complex.ofReal_natCast], hw⟩

end OrdinaryReduction.WeilData
end
end

/- Labels -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace OrdinaryReduction.WeilData
open Residues

structure Label (g p : ℕ) (P : ℤ[X]) where
  hp : p.Prime
  valuation : Above p
  a : Fin (2*g) → ℂ
  opp : Equiv.Perm (Fin (2*g))
  roots : univ.val.map a = P.aroots ℂ
  integral (i : Fin (2*g)) : IsIntegral ℤ (a i)
  reciprocal (i : Fin (2*g)) : a i * a (opp i) = p
  weight (i : Fin (2*g)) : ‖a i‖ ^ 2 = p
  coefficient : ℕ → ℕ → ℤ
  formula (h k : ℕ) :
    (coefficient h k : ℂ) = ∑ I ∈ univ.powersetCard h, ∏ i ∈ I, a i ^ k

variable {g p : ℕ} {P : ℤ[X]}

theorem label_exists (hp : p.Prime) (hm : P.Monic) (deg : P.natDegree = 2*g)
    (weil : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p) : Nonempty (Label g p P) :=
  let ⟨W⟩ := above_exists hp
  let ⟨a, opp, e, integ, pair, hw⟩ := enumerate hm deg weil
  have t := integerExterior hm a e
  ⟨⟨hp, W, a, opp, e, integ, pair, hw, fun h k => (t h k).choose,
    fun h k => (t h k).choose_spec⟩⟩

def Label.rank (L : Label g p P) : ℕ :=
  (L.valuation.packet L.hp L.a L.integral L.opp L.reciprocal).U.card

variable {V : Type} {q : V → ℕ} {Q : V → ℤ[X]}

def traceData (L : ∀ v, Label g (q v) (Q v)) : TraceData V where
  prime := q
  rank v := (L v).rank
  numerator h k v := (L v).coefficient h k

def localData (L : ∀ v, Label g (q v) (Q v)) (large : ∀ v, 2*g < q v) :
    (traceData L).LocalInput g (2*g) :=
  (traceData L).localOfLifts (fun v =>
    let Z := L v
    Z.valuation.toLift (A := traceData L) (v := v) (g := g)
      Z.hp Z.a Z.integral Z.opp Z.reciprocal rfl
      (fun h k _ _ _ => Z.formula h k)) large

end OrdinaryReduction.WeilData
end
end

/- Geometric -/
section
open Filter NumberField OrdinaryReduction WeilData Polynomial CategoryTheory
open scoped Topology
noncomputable section
namespace OrdinaryGeometry

variable {E : Type} [Field E] [NumberField E] {g : ℕ}

def kept (g : ℕ) (D : Set (FinitePlace E)) : Set (FinitePlace E) :=
  {v | v ∈ D ∧ (absNorm v).Prime ∧ 2*g < absNorm v}

theorem cofiniteKept {D : Set (FinitePlace E)} (h : D ∈ cofinite) (g : ℕ) :
    ∀ᶠ v in cofinite, (absNorm v).Prime → v ∈ kept g D :=
  have large : ∀ᶠ v : FinitePlace E in cofinite, 2*g < absNorm v :=
    (bounded_places_finite (L := E) Set.univ (2*g : ℕ)).subset
      fun _ hv => ⟨Set.mem_univ _, Nat.cast_le.mpr (le_of_not_gt hv)⟩
  (Eventually.and (show ∀ᶠ v in cofinite, v ∈ D from h) large).mono fun _ hv hp =>
    ⟨hv.1, hp, hv.2⟩

structure Labels (E : Type) [Field E] [NumberField E] (g : ℕ) where
  D : Set (FinitePlace E)
  full : D ∈ cofinite
  P : kept g D → ℤ[X]
  L (v : kept g D) : Label g (absNorm v.val) (P v)

namespace Labels

def primes (Z : Labels E g) : PrimeData (kept g Z.D) where
  toTraceData := traceData Z.L
  isPrime v := (Z.L v).hp
  finite x :=
    ((bounded_places_finite (L := E) Set.univ x).preimage
      (Subtype.val_injective (p := fun v => v ∈ kept g Z.D)).injOn).subset
      fun _ h => ⟨Set.mem_univ _, h⟩
  degree := Module.finrank ℚ E
  degPos := Module.finrank_pos

def input (Z : Labels E g) (hg : 0 < g) {S : Set (FinitePlace E)}
    (ordinary : ∀ v, (Z.L v).rank = g → v.val ∈ S)
    (probes : Z.primes.Probes g) : RetainedInput E g S where
  V := kept g Z.D
  P := Z.primes
  degree_eq := rfl
  realized := ⟨Subtype.val, Subtype.val_injective, fun _ => rfl, ordinary⟩
  full := (cofiniteKept Z.full g).mono fun v hv hp => ⟨⟨v,hv hp⟩,rfl⟩
  B := 2*g
  two := by omega
  localData := localData Z.L (fun v => v.property.2.2)
  probes := probes

/-- The good-model argument may provide its polynomials outside a finite
exceptional set. Every choice keeps the roots with their multiplicities. -/
theorem of_polynomials {Q : FinitePlace E → ℤ[X]} (D : Set (FinitePlace E))
    (full : D ∈ cofinite) (hm : ∀ v ∈ D, (Q v).Monic)
    (degree : ∀ v ∈ D, (Q v).natDegree = 2*g)
    (weight : ∀ v ∈ D, ∀ z : ℂ, aeval z (Q v) = 0 → ‖z‖ ^ 2 = absNorm v) :
    ∃ Z : Labels E g, Z.D = D ∧ ∀ v, Z.P v = Q v.val :=
  have t (v : kept g D) : Nonempty (Label g (absNorm v.val) (Q v.val)) :=
    label_exists v.property.2.1 (hm _ v.property.1) (degree _ v.property.1)
      (weight _ v.property.1)
  ⟨⟨D,full,fun v => Q v.val, fun v => Classical.choice (t v)⟩,rfl,fun _ => rfl⟩

end Labels

/-- At this stage the outstanding parts are the Tate realization, the
geometric ordinary implication on its Frobenius labels and the probes. -/
def GeometricSupply : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 0 < d →
    ∀ (A : Over (Base K)) [GrpObj A], Abelian d A →
      ∃ T : TateCoordinates A d, T.EntriesContinuous ∧
        ∀ (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
          [NumberField E], (E.fixingSubgroup : Set (AutOver K)) = T.connectedKernel →
          T.PolynomialContinuation E.fixingSubgroup →
          ∃ Z : Labels E d,
            (∀ v, (Z.L v).rank = d → v.val ∈ goodOrdinary (L := E) d A) ∧
              Z.primes.Probes d

theorem retained_of_geometric (supply : GeometricSupply) : RetainedConstruction :=
  fun K _ _ d hd A _ ha =>
    let ⟨T, cont, give⟩ := supply K d hd A ha
    let ⟨E, fin, kernel, conn, uniq⟩ := TateCoordinates.connectedField (T := T) cont
    letI : FiniteDimensional K E := fin
    letI : NumberField E := NumberField.of_module_finite K E
    let ⟨Z, ord, probes⟩ := give E kernel uniq
    ⟨E, inferInstance, inferInstance, inferInstance, fin, conn, ⟨Z.input hd ord probes⟩⟩

theorem connected_of_geometric (supply : GeometricSupply) : ConnectedDensityOne :=
  connected_of_retained (retained_of_geometric supply)

end OrdinaryGeometry
end
end

/- KernelTorsion -/
section
open scoped Classical
noncomputable section
namespace OrdinaryReduction.KernelCount

variable {G : Type} [CommGroup G] {p : ℕ}

/-- The order-p torsion is the p-primary part of the kernel if the
endomorphism acts by multiplication by p on all p²-torsion. -/
theorem kernel_card (hp : p.Prime) (f : G →* G) [Finite f.ker]
    (acts : ∀ x : G, x ^ (p^2 : ℕ) = 1 → f x = x ^ p) :
    ∃ r b : ℕ, Nat.card {x : G // x ^ p = 1} = p ^ r ∧
      Nat.card f.ker = p ^ r * b ∧ ¬ p ∣ b :=
  letI : Fact p.Prime := ⟨hp⟩
  let ψ : f.ker →* f.ker := powMonoidHom p
  have sub (x : G) (hx : x ^ p = 1) : x ∈ f.ker :=
    MonoidHom.mem_ker.mpr ((acts x (by rw [pow_two, pow_mul, hx, one_pow])).trans hx)
  let e : {x : G // x ^ p = 1} ≃ ψ.ker :=
    { toFun := fun x => ⟨⟨x.val, sub x.val x.property⟩, MonoidHom.mem_ker.mpr
        (Subtype.ext x.property)⟩
      invFun := fun x => ⟨x.val.val,
        congrArg Subtype.val (show x.val ^ p = 1 from MonoidHom.mem_ker.mp x.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have group : IsPGroup p ψ.ker := fun x =>
    ⟨1, Subtype.ext (by simpa only [pow_one] using!
      (show x.val ^ p = 1 from MonoidHom.mem_ker.mp x.property))⟩
  let ⟨r, hr⟩ := group.exists_card_eq
  have hcard : Nat.card f.ker = p ^ r * Nat.card ψ.range :=
    ψ.ker.card_mul_index.symm.trans (congrArg₂ (· * ·) hr (Subgroup.index_ker ψ))
  have rest : ¬ p ∣ Nat.card ψ.range :=
    fun dv =>
      let ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p dv
      let ⟨x, ex⟩ := MonoidHom.mem_range.mp y.property
      have yp : y ^ p = 1 := hy ▸ pow_orderOf_eq_one y
      have xp : x ^ p = y.val := ex
      have xx : x.val ^ (p^2 : ℕ) = 1 :=
        have eqWitness : (x ^ p) ^ p = (1 : f.ker) :=
          (congrArg (· ^ p) xp).trans (congrArg Subtype.val yp)
        by simpa only [pow_two, pow_mul, Subgroup.coe_pow, Subgroup.coe_one] using
          congrArg Subtype.val eqWitness
      have one : x.val ^ p = 1 := (acts x.val xx).symm.trans (MonoidHom.mem_ker.mp x.property)
      have ye : y = 1 := Subtype.ext (xp.symm.trans (Subtype.ext one))
      hp.ne_one (hy.symm.trans ((congrArg orderOf ye).trans orderOf_one))
  ⟨r, _, (Nat.card_congr e).trans hr, hcard, rest⟩

/-- Any injective endomorphism fixes the whole p²-torsion after one
positive power, provided that torsion group is finite. -/
theorem torsion_period (p : ℕ) (u : G →* G) (inj : Function.Injective u)
    [Finite {x : G // x ^ (p^2 : ℕ) = 1}] :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, d ∣ m →
      ∀ x : G, x ^ (p^2 : ℕ) = 1 → (u : G → G)^[m] x = x :=
  let T := {x : G // x ^ (p^2 : ℕ) = 1}
  let f : T → T := fun x => ⟨u x.val, (map_pow u _ _).symm.trans
    ((congrArg u x.property).trans (map_one u))⟩
  have fi : Function.Injective f := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  let e : Equiv.Perm T := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  have he (m : ℕ) (x : T) : ((e ^ m) x).val = (u : G → G)^[m] x.val :=
    Nat.rec (motive := fun i => ((e ^ i) x).val = (u : G → G)^[i] x.val) rfl
      (fun i ih =>
        by
          rw [pow_succ' e i, Equiv.Perm.mul_apply, Function.iterate_succ_apply']
          exact congrArg u ih) m
  ⟨orderOf e, orderOf_pos e, fun m hm x hx =>
    (he m ⟨x,hx⟩).symm.trans
      (congrArg (fun w : Equiv.Perm T => (w ⟨x,hx⟩).val)
        (orderOf_dvd_iff_pow_eq_one.mp hm))⟩

theorem geometric_acts (p m : ℕ) (u f : G →* G)
    (fix : ∀ x : G, x ^ (p^2 : ℕ) = 1 → (u : G → G)^[m] x = x)
    (eval : ∀ x, f x = ∏ i ∈ Finset.range p, (u : G → G)^[m*i] x) :
    ∀ x : G, x ^ (p^2 : ℕ) = 1 → f x = x ^ p :=
  fun x hx =>
    calc
      _ = _ := eval x
      _ = ∏ _i ∈ Finset.range p, x := Finset.prod_congr rfl fun i _ =>
        (congrFun (Function.iterate_mul (u : G → G) m i) x).trans
          (Function.iterate_fixed (fix x hx) i)
      _ = _ := by rw [Finset.prod_const, Finset.card_range]

end OrdinaryReduction.KernelCount
end
end

/- KernelFactor -/
section
open IsLocalRing Finset
open scoped Classical
noncomputable section
namespace OrdinaryReduction.KernelCount

variable {ι R : Type} [Fintype ι] [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]

private theorem repeatValue {α : Type} [Finite α] (f : ℕ → α) :
    ∃ a b, a < b ∧ f b = f a :=
  let ⟨a,b,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite f
  (lt_or_gt_of_ne ne).elim (fun lt => ⟨a,b,lt,h.symm⟩) (fun gt => ⟨b,a,gt,h⟩)

omit [IsLocalRing R] in
theorem periodic {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (x : ι → R)
    (hi : ∀ i, IsIntegral ℤ (x i)) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ ∀ i, IsUnit (x i) → (p : R)^2 ∣ x i ^ m - 1 :=
  let S := Algebra.adjoin ℤ (Set.range x)
  letI : Module.Finite ℤ S := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range x) (fun _ ⟨i,e⟩ => e ▸ hi i)
  letI : Ring.HasFiniteQuotients S := .of_module_finite ℤ _
  let I := Ideal.span {(p : S)^2}
  have nz : I ≠ ⊥ := fun h =>
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne') (Ideal.span_singleton_eq_bot.mp h)
  letI : Finite (S ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient nz
  let y (i : ι) : S := ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let f (n : ℕ) (i : ι) := Ideal.Quotient.mk I (y i ^ (d*n))
  let ⟨a,b,lt,e⟩ := repeatValue f
  ⟨d*(b-a), Nat.mul_pos hd (Nat.sub_pos_of_lt lt), dvd_mul_right _ _,
    fun i u =>
      have div : (p : S)^2 ∣ y i ^ (d*b) - y i ^ (d*a) :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun e i))
      have mapped : (p : R)^2 ∣ x i ^ (d*b) - x i ^ (d*a) :=
        by simpa only [map_pow, map_natCast, map_sub] using! map_dvd S.val div
      have exp : d*b = d*a + d*(b-a) :=
        by rw [← Nat.left_distrib, Nat.add_sub_of_le lt.le]
      have id : x i ^ (d*b) - x i ^ (d*a) = x i ^ (d*a) * (x i ^ (d*(b-a)) - 1) :=
        by rw [exp, pow_add, mul_sub, mul_one]
      (u.pow (d*a)).dvd_mul_left.mp (id ▸ mapped)⟩

def geometric (p : ℕ) (u : R) : R := ∑ i ∈ range p, u ^ i

omit [CharZero R] [IsDomain R] in
theorem factorUnit {p : ℕ} [CharP (ResidueField R) p] (u : R)
    (hu : (p : R)^2 ∣ u - 1) : ∃ v, IsUnit v ∧ geometric p u = (p : R) * v :=
  have div (i : ℕ) : (p : R)^2 ∣ u ^ i - 1 :=
    (geom_sum_mul u i) ▸ dvd_mul_of_dvd_right hu _
  have sub : (p : R)^2 ∣ geometric p u - p :=
    have E : ∑ i ∈ range p, (u ^ i - 1) = geometric p u - p :=
      by simp [sum_sub_distrib, geometric]
    E ▸ dvd_sum (fun i _ => div i)
  let ⟨w, hw⟩ := sub
  have unit : IsUnit (1 + (p : R) * w) :=
    (residue_ne_zero_iff_isUnit _).mp
      (by simp)
  ⟨_, unit, (sub_eq_iff_eq_add.mp hw).trans (by ring)⟩

omit [CharZero R] [IsDomain R] in
theorem factorNonunit {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (x : R) (h : ¬ IsUnit x) :
    IsUnit (geometric p (x ^ m)) :=
  have z : residue R x = 0 := Classical.byContradiction
    fun ne => h ((residue_ne_zero_iff_isUnit x).mp ne)
  have e : residue R (geometric p (x ^ m)) = 1 :=
    calc
      _ = ∑ i ∈ range p, residue R ((x ^ m) ^ i) := map_sum _ _ _
      _ = _ := (sum_eq_single_of_mem 0 (mem_range.mpr hp)
        (fun i _ ne => by rw [map_pow, map_pow, z, zero_pow hm.ne', zero_pow ne])).trans
          (by rw [pow_zero, map_one])
  (residue_ne_zero_iff_isUnit _).mp (e.trans_ne one_ne_zero)

theorem determinant {p d : ℕ} [CharP (ResidueField R) p]
    (hp : 0 < p) (hd : 0 < d) (x : ι → R) (hi : ∀ i, IsIntegral ℤ (x i)) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ ∃ v : R, IsUnit v ∧
      (∏ i, geometric p (x i ^ m)) =
        (p : R)^(univ.filter (fun i => residue R (x i) ≠ 0)).card * v :=
  let ⟨m, hm, hd', h⟩ := periodic hp hd x hi
  let c (i : ι) := if residue R (x i) ≠ 0 then (p : R) else 1
  have split (i : ι) : ∃ v : R, IsUnit v ∧ geometric p (x i ^ m) = c i * v :=
    if e : residue R (x i) ≠ 0 then
      have u := (residue_ne_zero_iff_isUnit _).mp e
      by simpa only [c, ite_eq_left e] using factorUnit (x i ^ m) (h i u)
    else
      have n : ¬ IsUnit (x i) := fun u => e ((residue_ne_zero_iff_isUnit _).mpr u)
      ⟨_, factorNonunit hp hm (x i) n, by simp only [c, ite_eq_right e, one_mul]⟩
  let v (i : ι) := (split i).choose
  have vn (i : ι) : residue R (v i) ≠ 0 :=
    (residue_ne_zero_iff_isUnit _).mpr (split i).choose_spec.1
  have prod : IsUnit (∏ i, v i) :=
    (residue_ne_zero_iff_isUnit _).mp
      ((map_prod _ _ _).trans_ne (prod_ne_zero_iff.mpr fun i _ => vn i))
  have eqWitness : ∏ i, c i = (p : R)^(univ.filter (fun i => residue R (x i) ≠ 0)).card :=
    (prod_filter (fun i => residue R (x i) ≠ 0) (fun _ => (p : R))).symm.trans
      (prod_const _)
  ⟨m, hm, hd', _, prod, calc
    _ = ∏ i, c i * v i := prod_congr rfl fun i _ => (split i).choose_spec.2
    _ = _ := by rw [prod_mul_distrib, eqWitness]⟩

theorem exponent_le {p : ℕ} [CharP (ResidueField R) p] (hp : 0 < p)
    {r s : ℕ} {u w : R} (hu : IsUnit u) (e : (p : R)^r * u = (p : R)^s * w) :
    s ≤ r :=
  le_of_not_gt fun lt =>
    have ne : (p : R)^r ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')
    have f : u = (p : R)^(s-r) * w :=
      mul_left_cancel₀ ne (e.trans (by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le lt.le]))
    (residue_ne_zero_iff_isUnit _).mpr hu
      (by rw [f, map_mul, map_pow, map_natCast, CharP.cast_eq_zero,
        zero_pow (Nat.sub_pos_of_lt lt).ne', zero_mul])

end OrdinaryReduction.KernelCount
end
end

/- KernelCount -/
section
open Finset IsLocalRing
open scoped Classical
noncomputable section
namespace OrdinaryReduction.KernelCount

variable {ι R : Type} [Fintype ι] [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
variable {p : ℕ} [CharP (ResidueField R) p] {G : Type} [CommGroup G]

theorem rank_count (hp : p.Prime) (x : ι → R) (hi : ∀ i, IsIntegral ℤ (x i))
    (u : G →* G) (inj : Function.Injective u)
    [Finite {y : G // y ^ (p^2 : ℕ) = 1}]
    (data : ∀ m : ℕ, 0 < m → ∃ f : G →* G, Finite f.ker ∧
      (∀ y, f y = ∏ i ∈ range p, (u : G → G)^[m*i] y) ∧
      (Nat.card f.ker : R) = ∏ i, geometric p (x i ^ m)) :
    Nat.card {y : G // y ^ p = 1} =
      p ^ (univ.filter fun i => residue R (x i) ≠ 0).card :=
  let ⟨d,hd,fix⟩ := torsion_period p u inj
  let ⟨m,hm,dv,v,hv,det⟩ := determinant hp.pos hd x hi
  let ⟨f,fin,eval,card⟩ := data m hm
  letI : Finite f.ker := fin
  let ⟨r,b,count,deg,nb⟩ := kernel_card hp f (geometric_acts p m u f (fix m dv) eval)
  let s := (univ.filter fun i => residue R (x i) ≠ 0).card
  have E : (p : R)^r * b = (p : R)^s * v :=
    have norm : (Nat.card f.ker : R) = (p : R)^r * b := by rw [deg, Nat.cast_mul, Nat.cast_pow]
    norm.symm.trans (card.trans det)
  have bu : IsUnit (b : R) :=
    (residue_ne_zero_iff_isUnit _).mp fun e =>
      nb ((CharP.cast_eq_zero_iff (ResidueField R) p b).mp
        ((map_natCast _ _).symm.trans e))
  have eqWitness : r = s :=
    le_antisymm (exponent_le hp.pos hv E.symm) (exponent_le hp.pos bu E)
  count.trans (congrArg (p ^ ·) eqWitness)

open WeilData

theorem label_count {g : ℕ} {P : Polynomial ℤ} (L : Label g p P)
    (u : G →* G) (inj : Function.Injective u)
    [Finite {y : G // y ^ (p^2 : ℕ) = 1}]
    (data : ∀ m : ℕ, 0 < m → ∃ f : G →* G, Finite f.ker ∧
      (∀ y, f y = ∏ i ∈ range p, (u : G → G)^[m*i] y) ∧
      (Nat.card f.ker : ℂ) = ∏ i, geometric p (L.a i ^ m)) :
    Nat.card {y : G // y ^ p = 1} = p ^ L.rank :=
  let V := L.valuation.V
  letI : CharP (ResidueField V) p := L.valuation.char
  let x : Fin (2*g) → V := fun i => ⟨L.a i, L.valuation.integral _ (L.integral i)⟩
  have int (i : Fin (2*g)) : IsIntegral ℤ (x i) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := V) (B := ℂ)).mp (L.integral i)
  rank_count L.hp x int u inj fun m hm =>
    let ⟨f,fin,eval,eqWitness⟩ := data m hm
    ⟨f,fin,eval, V.toSubring.subtype_injective
      (by simpa only [map_natCast, map_prod, geometric, map_sum, map_pow] using! eqWitness)⟩

end OrdinaryReduction.KernelCount
end
end

/- KernelResultant -/
section
open Polynomial Finset Matrix
noncomputable section
namespace OrdinaryReduction.KernelCount

variable {P : ℤ[X]} {g p m : ℕ}

theorem int_resultant (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (hm : P.Monic) (Q : ℤ[X]) :
    (P.resultant Q P.natDegree Q.natDegree : Ω) =
    ((P.aroots Ω).map fun z => aeval z Q).prod :=
  have t := resultant_eq_prod_eval (P.map (algebraMap ℤ Ω)) (Q.map (algebraMap ℤ Ω))
    Q.natDegree natDegree_map_le (IsAlgClosed.splits _)
  by simpa only [resultant_map_map, aroots_def, hm.natDegree_map,
    (hm.map _).leadingCoeff, one_pow, one_mul, algebraMap_int_eq, Int.coe_castRingHom,
    eval_map, aeval_def] using t

def kernelPoly (p m : ℕ) : ℤ[X] := ∑ i ∈ range p, X ^ (m*i)

theorem kernel_value {R : Type} [CommRing R] (p m : ℕ) (z : R) :
    aeval z (kernelPoly p m) = geometric p (z ^ m) := by
  simp only [kernelPoly, geometric, map_sum, map_pow, aeval_X, pow_mul]

open WeilData

theorem kernel_degree (L : Label g p P) (hP : P.Monic) (m : ℕ) :
    (P.resultant (kernelPoly p m) P.natDegree (kernelPoly p m).natDegree : ℂ) =
      ∏ i, geometric p (L.a i ^ m) := by
  rw [int_resultant ℂ hP, ← L.roots, Multiset.map_map]
  simp only [Function.comp_def, kernel_value]
  rfl

theorem kernel_nonzero (L : Label g p P) (hm : 0 < m) :
    (∏ i, geometric p (L.a i ^ m)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ =>
    have h : 1 < ‖L.a i‖ ^ 2 := (Nat.one_lt_cast.mpr L.hp.one_lt).trans_eq (L.weight i).symm
    have hu : 1 < ‖L.a i‖ := lt_of_not_ge fun le =>
      not_lt_of_ge (pow_le_one₀ (norm_nonneg _) le) h
    have hv : 1 < ‖(L.a i ^ m) ^ p‖ :=
      by simpa only [norm_pow] using one_lt_pow₀ (one_lt_pow₀ hu hm.ne') L.hp.ne_zero
    fun e =>
      have q : geometric p (L.a i ^ m) * (L.a i ^ m - 1) = (L.a i ^ m) ^ p - 1 :=
        geom_sum_mul _ _
      have r : (L.a i ^ m) ^ p = 1 := sub_eq_zero.mp
        (q.symm.trans ((congrArg (· * _) e).trans (zero_mul _)))
      ne_of_gt hv ((congrArg norm r).trans norm_one)

theorem matrix_resultant {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    [CharZero Ω] [IsAlgClosed Ω] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hP : P.Monic) (char : M.charpoly = P.map (Int.castRingHom k)) (Q : ℤ[X])
    (formula : algebraMap k Ω (aeval M Q).det =
      ((M.charpoly.aroots Ω).map fun z => aeval z Q).prod) :
    (aeval M Q).det = (P.resultant Q P.natDegree Q.natDegree : k) :=
  have roots : M.charpoly.aroots Ω = P.aroots Ω :=
    have h : (algebraMap k Ω).comp (Int.castRingHom k) = algebraMap ℤ Ω :=
      RingHom.ext fun x => by simp
    by rw [aroots_def, aroots_def, char, Polynomial.map_map, h]
  (algebraMap k Ω).injective (by rw [formula, roots, map_intCast, int_resultant Ω hP])

end OrdinaryReduction.KernelCount
end
end

/- KernelPeriodic -/
section
open Finset Function
namespace OrdinaryReduction.KernelCount

theorem fixed_of_geometric {G : Type} [CommGroup G] {p m : ℕ}
    (u : G →* G) (y : G)
    (hy : ∏ i ∈ range p, (u : G → G)^[m*i] y = 1) :
    IsPeriodicPt (u : G → G) (m*p) y :=
  let a := fun i : ℕ => (u : G → G)^[m*i] y
  have E (i : ℕ) : a (i+1) = (u : G → G)^[m] (a i) :=
    by rw [show a (i+1) = (u : G → G)^[m*(i+1)] y from rfl, Nat.mul_succ, Nat.add_comm,
      iterate_add_apply]
  have F (r : ℕ) : (u : G → G)^[r] (∏ i ∈ range p, a i) =
      ∏ i ∈ range p, (u : G → G)^[r] (a i) := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [iterate_succ_apply', ih, map_prod]
  have one (r : ℕ) : (u : G → G)^[r] 1 = 1 :=
    IsFixedPt.iterate (f := (u : G → G)) (map_one u) r
  have shifted : ∏ i ∈ range p, a (i+1) = 1 :=
    calc
      _ = ∏ i ∈ range p, (u : G → G)^[m] (a i) := prod_congr rfl fun i _ => E i
      _ = _ := (F m).symm.trans ((congrArg ((u : G → G)^[m]) hy).trans (one m))
  have top := (prod_range_succ a p).symm.trans (prod_range_succ' a p)
  have f : ∏ i ∈ range p, a i = 1 := hy
  have a0 : a 0 = y := by simp [a]
  show a p = y from by simpa only [shifted, f, a0, one_mul, mul_one] using top

end OrdinaryReduction.KernelCount
end

/- KernelNil -/
section
open IsLocalRing Function
noncomputable section
namespace OrdinaryReduction.KernelCount

variable (k R : Type) [Field k] [IsAlgClosed k] [CommRing R] [IsLocalRing R]
  [Algebra k R] [Module.Finite k R]

theorem residue_retraction : Nonempty (R →ₐ[k] k) :=
  have hb : Function.Bijective (algebraMap k (ResidueField R)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := AlgEquiv.ofBijective (Algebra.ofId k (ResidueField R)) hb
  ⟨(e.symm : ResidueField R →ₐ[k] k).comp (IsScalarTower.toAlgHom k R _)⟩

theorem frobenius_factor {p d : ℕ} [Fact p.Prime] [CharP R p] (hd : 0 < d) :
    ∃ (n : ℕ) (r : R →ₐ[k] k) (s : k →+* R),
      iterateFrobenius R p (d*n) = s.comp r.toRingHom :=
  letI : IsArtinianRing R := IsArtinianRing.of_finite k R
  let ⟨r⟩ := residue_retraction k R
  have sur : Function.Surjective r := fun c => ⟨algebraMap k R c, r.commutes c⟩
  let ⟨N,hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  have hk : (RingHom.ker r) ^ N = ⊥ :=
    by rwa [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r sur),
      ← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have bd : N ≤ p ^ (d*N) :=
    Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N).trans
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_mul_of_pos_left N hd)))
  let F := iterateFrobenius R p (d*N)
  have kill (x : R) (hx : x ∈ RingHom.ker r) : F x = 0 :=
    have mem : x ^ (p ^ (d*N)) ∈ (RingHom.ker r) ^ (p ^ (d*N)) :=
      Ideal.pow_mem_pow hx _
    Ideal.mem_bot.mp (show x ^ (p ^ (d*N)) ∈ (⊥ : Ideal R) from
      by rwa [pow_eq_zero_of_le bd hk] at mem)
  ⟨N, r, F.comp (algebraMap k R), RingHom.ext fun x =>
    have zero := kill (x - algebraMap k R (r x)) (by simp [RingHom.mem_ker])
    sub_eq_zero.mp ((map_sub F _ _).symm.trans zero)⟩

end OrdinaryReduction.KernelCount
end
end

/- KernelRigidity -/
section
open CategoryTheory AlgebraicGeometry Function
noncomputable section
namespace OrdinaryReduction.KernelCount

variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [IsLocalRing R]
  [Algebra k R] [Module.Finite k R]
  {p d : ℕ} [Fact p.Prime] [CharP R p]

omit [IsLocalRing R] in
theorem projected_iterate {Z : Scheme.{0}} {X : Type} (u : X → X)
    (pr : X → (Spec (.of R) ⟶ Z))
    (step : ∀ x, pr (u x) = Spec.map (CommRingCat.ofHom (frobenius R p)) ≫ pr x)
    (x : X) (n : ℕ) :
    pr (u^[n] x) = Spec.map (CommRingCat.ofHom (iterateFrobenius R p n)) ≫ pr x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', step, ih, ← Category.assoc, ← Spec.map_comp,
      Nat.add_comm, iterateFrobenius_add, iterateFrobenius_one]
    rfl

/-- Two periodic points agreeing modulo the maximal ideal coincide if the
projected action is Frobenius on the source. -/
theorem periodic_unique {Z : Scheme.{0}} {X : Type} (u : X → X)
    (pr : X → (Spec (.of R) ⟶ Z)) (inj : Injective pr)
    (step : ∀ x, pr (u x) = Spec.map (CommRingCat.ofHom (frobenius R p)) ≫ pr x)
    {x y : X} (hd : 0 < d) (hx : IsPeriodicPt u d x) (hy : IsPeriodicPt u d y)
    (red : ∀ r : R →ₐ[k] k, Spec.map (CommRingCat.ofHom r.toRingHom) ≫ pr x =
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ pr y) : x = y :=
  let ⟨n,r,s,hs⟩ := frobenius_factor k R (p := p) hd
  have E (a : X) (ha : IsPeriodicPt u d a) : pr a =
      Spec.map (CommRingCat.ofHom s) ≫ Spec.map (CommRingCat.ofHom r.toRingHom) ≫ pr a :=
    calc
      _ = pr (u^[d*n] a) := congrArg pr (ha.mul_const n).eq.symm
      _ = _ := by rw [projected_iterate u pr step, hs, ← Category.assoc, ← Spec.map_comp]; rfl
  inj ((E x hx).trans (((congrArg (fun z => Spec.map (CommRingCat.ofHom s) ≫ z) (red r))).trans
    (E y hy).symm))

end OrdinaryReduction.KernelCount
end
end

/- KernelMatrix -/
section
open Polynomial Finset Matrix
noncomputable section
namespace OrdinaryReduction.KernelCount
open WeilData

variable {P : ℤ[X]} {g p n : ℕ} {k Ω : Type}
  [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]

theorem matrix_degree (L : Label g p P) (hP : P.Monic)
    (M : Matrix (Fin n) (Fin n) k)
    (char : M.charpoly = P.map (Int.castRingHom k))
    (formula : ∀ Q : ℤ[X], algebraMap k Ω (aeval M Q).det =
      ((M.charpoly.aroots Ω).map fun z => aeval z Q).prod)
    (m D : ℕ) (deg : (aeval M (kernelPoly p m)).det = D) :
    (D : ℂ) = ∏ i, geometric p (L.a i ^ m) :=
  have t := deg.symm.trans (matrix_resultant M hP char _ (formula _))
  have s : (D : ℤ) = P.resultant (kernelPoly p m) P.natDegree (kernelPoly p m).natDegree :=
    Int.cast_injective (α := k) (by simpa only [Int.cast_natCast] using t)
  by rw [← kernel_degree L hP, ← s, Int.cast_natCast]

theorem matrix_count {G : Type} [CommGroup G]
    (L : Label g p P) (hP : P.Monic)
    (M : Matrix (Fin n) (Fin n) k)
    (char : M.charpoly = P.map (Int.castRingHom k))
    (formula : ∀ Q : ℤ[X], algebraMap k Ω (aeval M Q).det =
      ((M.charpoly.aroots Ω).map fun z => aeval z Q).prod)
    (u : G →* G) (inj : Function.Injective u)
    [Finite {y : G // y ^ (p^2 : ℕ) = 1}]
    (data : ∀ m : ℕ, 0 < m → ∃ (f : G →* G) (D : ℕ),
      (∀ y, f y = ∏ i ∈ range p, (u : G → G)^[m*i] y) ∧
      (aeval M (kernelPoly p m)).det = D ∧ (D ≠ 0 → Nat.card f.ker = D)) :
    Nat.card {y : G // y ^ p = 1} = p ^ L.rank :=
  label_count L u inj fun m hm =>
    let ⟨f,D,eval,deg,eqWitness⟩ := data m hm
    have t := matrix_degree L hP M char formula m D deg
    have nz : D ≠ 0 := fun h =>
      kernel_nonzero L hm (t.symm.trans ((congrArg Nat.cast h).trans (Nat.cast_zero)))
    have card := eqWitness nz
    ⟨f, Nat.finite_of_card_ne_zero (card.trans_ne nz), eval, (congrArg Nat.cast card).trans t⟩

end OrdinaryReduction.KernelCount
end
end

/- ValuationRing -/
section
open IsDedekindDomain NumberField
noncomputable section
namespace OrdinaryGeometry

variable {L : Type} [Field L] [NumberField L] (v : FinitePlace L)

abbrev valuationRing : ValuationSubring L := (v.valuation L).valuationSubring

/-- The subring used in the reduction data and the abstract localization
are isomorphic over the global ring of integers. Their maps into L agree. -/
theorem valuation_localization :
    ∃ e : DVR v ≃+* valuationRing v,
      (valuationRing v).subtype.comp e.toRingHom =
        IsLocalization.lift (M := v.asIdeal.primeCompl) (g := algebraMap (𝓞 L) L)
          (fun y => isUnit_iff_ne_zero.mpr fun h =>
            y.property ((IsFractionRing.to_map_eq_zero_iff.mp h).symm ▸ v.asIdeal.zero_mem)) :=
  have t : valuationRing v = v.valuationSubringAtPrime L :=
    (v.valuationSubringAtPrime_eq_valuationSubring (K := L)).symm
  by
    rw [t]
    let e := IsLocalization.algEquiv v.asIdeal.primeCompl (DVR v) (v.valuationSubringAtPrime L)
    refine ⟨e.toRingEquiv, IsLocalization.ringHom_ext v.asIdeal.primeCompl ?_⟩
    exact RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        IsLocalization.lift_eq]
      exact congrArg (v.valuationSubringAtPrime L).subtype (e.commutes x)

end OrdinaryGeometry
end
end

/- ModelPullback -/
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped MonObj MonoidalCategory
noncomputable section
namespace OrdinaryGeometry.Models

variable {S T : Scheme.{0}} (f : S ⟶ T) (X : Over T) [GrpObj X]

abbrev pb := (Over.pullback f).obj X

instance pbGroup : GrpObj (pb f X) := Functor.grpObjObj

abbrev project : (pb f X).left ⟶ X.left := pullback.fst X.hom f

theorem project_mul (U : Over S) (x y : U ⟶ pb f X)
    (a b : Over.mk (U.hom ≫ f) ⟶ X)
    (ha : a.left = x.left ≫ project f X) (hb : b.left = y.left ≫ project f X) :
    (a*b).left = (x*y).left ≫ project f X :=
  have pair : (lift a b).left =
      (lift x y).left ≫ (Functor.LaxMonoidal.μ (Over.pullback f) X X).left ≫
        pullback.fst (X ⊗ X).hom f :=
    pullback.hom_ext
      (by rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst,
        Over.lift_left, pullback.lift_fst, Over.lift_left, pullback.lift_fst_assoc, ha])
      (by rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd,
        Over.lift_left, pullback.lift_snd, Over.lift_left, pullback.lift_snd_assoc, hb])
  calc
    _ = (lift a b).left ≫ (MonObj.mul (X := X)).left := rfl
    _ = _ := by
      rw [pair]
      change _ = ((lift x y).left ≫ ((Functor.LaxMonoidal.μ (Over.pullback f) X X).left ≫
        ((Over.pullback f).map (MonObj.mul (X := X))).left)) ≫ pullback.fst _ _
      simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst]

end OrdinaryGeometry.Models
end
end

/- ModelSquare -/
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped MonObj MonoidalCategory
noncomputable section
namespace OrdinaryGeometry.Models

variable {S T : Scheme.{0}} {f : S ⟶ T}
  {X : Over T} [GrpObj X] {Y : Over S} [GrpObj Y] {pr : Y.left ⟶ X.left}

structure Square (f : S ⟶ T) (X : Over T) [GrpObj X] (Y : Over S) [GrpObj Y]
    (pr : Y.left ⟶ X.left) : Prop where
  cartesian : IsPullback pr Y.hom X.hom f
  mul (U : Over S) (x y : U ⟶ Y)
    (a b : Over.mk (U.hom ≫ f) ⟶ X)
    (ha : a.left = x.left ≫ pr) (hb : b.left = y.left ≫ pr) :
    (a*b).left = (x*y).left ≫ pr

theorem standard (f : S ⟶ T) (X : Over T) [GrpObj X] :
    Square f X (pb f X) (project f X) :=
  ⟨IsPullback.of_hasPullback _ _, project_mul f X⟩

def Square.iso (h : Square f X Y pr) : Y ≅ pb f X :=
  Over.isoMk h.cartesian.isoPullback h.cartesian.isoPullback_hom_snd

def Square.down (h : Square f X Y pr) {U : Over S} (x : U ⟶ Y) :
    Over.mk (U.hom ≫ f) ⟶ X :=
  Over.homMk (x.left ≫ pr) (by rw [Category.assoc, h.cartesian.w,
    ← Category.assoc, Over.w]; rfl)

theorem Square.ext (h : Square f X Y pr) {U : Over S} {x y : U ⟶ Y}
    (eqWitness : x.left ≫ pr = y.left ≫ pr) : x = y :=
  Over.OverMorphism.ext (h.cartesian.hom_ext eqWitness (by rw [Over.w, Over.w]))

theorem Square.preserves (h : Square f X Y pr) (U : Over S) (x y : U ⟶ Y) :
    (x*y) ≫ h.iso.hom = (x ≫ h.iso.hom) * (y ≫ h.iso.hom) :=
  have comp (z : U ⟶ Y) :
      (h.down z).left = (z ≫ h.iso.hom).left ≫ project f X :=
    show z.left ≫ pr = (z.left ≫ h.cartesian.isoPullback.hom) ≫ pullback.fst X.hom f from
      by rw [Category.assoc, h.cartesian.isoPullback_hom_fst]
  (standard f X).ext ((comp (x*y)).symm.trans
    ((h.mul U x y (h.down x) (h.down y) rfl rfl).symm.trans
      (project_mul f X U _ _ _ _ (comp x) (comp y))))

theorem Square.groupIso (h : Square f X Y pr) : IsMonHom h.iso.hom where
  one_hom :=
    have e := h.preserves (𝟙_ (Over S)) 1 1
    have e' := mul_eq_left.mp ((congrArg (· ≫ h.iso.hom) (mul_one (1 : 𝟙_ (Over S) ⟶ Y))).symm.trans e).symm
    by rw [MonObj.one_eq_one, MonObj.one_eq_one]; exact e'
  mul_hom := by
    rw [MonObj.mul_eq_mul, h.preserves, MonObj.mul_eq_mul, MonObj.comp_mul]
    simp

end OrdinaryGeometry.Models
end
end

/- ModelCompose -/
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Models

variable {S T V : Scheme.{0}} {f : S ⟶ T} {g : V ⟶ S}
  {X : Over T} [GrpObj X] {Y : Over S} [GrpObj Y] {Z : Over V} [GrpObj Z]
  {pr : Y.left ⟶ X.left} {q : Z.left ⟶ Y.left}

theorem Square.compose (h : Square f X Y pr) (i : Square g Y Z q) :
    Square (g ≫ f) X Z (q ≫ pr) where
  cartesian := i.cartesian.paste_horiz h.cartesian
  mul U x y a b ha hb :=
    let W := Over.mk (U.hom ≫ g)
    let w : Over.mk (W.hom ≫ f) ⟶ Over.mk (U.hom ≫ g ≫ f) :=
      Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
    have E := h.mul W (i.down x) (i.down y) (w ≫ a) (w ≫ b)
      (by change 𝟙 _ ≫ a.left = (x.left ≫ q) ≫ pr; rw [Category.id_comp, Category.assoc, ha])
      (by change 𝟙 _ ≫ b.left = (y.left ≫ q) ≫ pr; rw [Category.id_comp, Category.assoc, hb])
    have xy : i.down x * i.down y = i.down (x*y) :=
      Over.OverMorphism.ext (i.mul U x y _ _ rfl rfl)
    by
      rw [← MonObj.comp_mul, xy] at E
      change 𝟙 _ ≫ (a * b).left = ((x * y).left ≫ q) ≫ pr at E
      simpa only [Category.id_comp, Category.assoc] using E

def Square.points (h : Square f X Y pr) (U : Over S) :
    (U ⟶ Y) ≃* (Over.mk (U.hom ≫ f) ⟶ X) where
  toFun := h.down
  invFun a := Over.homMk (h.cartesian.lift a.left U.hom (Over.w a))
    (h.cartesian.lift_snd _ _ _)
  left_inv _ := h.ext (h.cartesian.lift_fst _ _ _)
  right_inv _ := Over.OverMorphism.ext (h.cartesian.lift_fst _ _ _)
  map_mul' x y := Over.OverMorphism.ext (h.mul U x y _ _ rfl rfl).symm

theorem Square.compare {T' : Scheme.{0}} {f' : S ⟶ T'} {X' : Over T'} [GrpObj X']
    {pr' : Y.left ⟶ X'.left} (h : Square f X Y pr) (i : Square f' X' Y pr') :
    ∃ e : pb f X ≅ pb f' X', IsMonHom e.hom :=
  letI := h.groupIso
  letI := i.groupIso
  ⟨h.iso.symm ≪≫ i.iso, show IsMonHom (h.iso.inv ≫ i.iso.hom) from inferInstance⟩

end OrdinaryGeometry.Models
end
end

/- LocalIso -/
section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Models

abbrev bar (R : Type) [CommRing R] [IsLocalRing R] := AlgebraicClosure (ResidueField R)

abbrev specialization (R : Type) [CommRing R] [IsLocalRing R] : Base (bar R) ⟶ Base R :=
  Spec.map (CommRingCat.ofHom ((algebraMap (ResidueField R) (bar R)).comp (residue R)))

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

def liftEquiv (e : R ≃+* S) : bar R ≃+* bar S :=
  IsAlgClosure.equivOfEquiv (bar R) (bar S) (ResidueField.mapEquiv e)

omit [IsLocalRing R] [IsLocalRing S] in
def specIso (e : R ≃+* S) : Base S ≅ Base R where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show e.toRingHom.comp e.symm.toRingHom = RingHom.id S from
        RingHom.ext fun x => e.apply_symm_apply x,
      CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id R from
        RingHom.ext fun x => e.symm_apply_apply x,
      CommRingCat.ofHom_id, Spec.map_id]

def pointIso (e : R ≃+* S) :
    Over.mk (specialization S ≫ (specIso e).hom) ≅ Over.mk (specialization R) :=
  have eqWitness : (liftEquiv e).toRingHom.comp ((algebraMap (ResidueField R) (bar R)).comp
      (residue R)) = ((algebraMap (ResidueField S) (bar S)).comp (residue S)).comp
        e.toRingHom :=
    RingHom.ext fun x => (IsAlgClosure.equivOfEquiv_algebraMap (bar R) (bar S)
      (ResidueField.mapEquiv e) (residue R x))
  Over.isoMk (specIso (liftEquiv e))
    (by
      change Spec.map (CommRingCat.ofHom (liftEquiv e).toRingHom) ≫ specialization R =
        specialization S ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
      unfold specialization
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, eqWitness])

theorem bar_char (e : R ≃+* S) : ringChar (bar S) = ringChar (bar R) :=
  letI : CharP (bar R) (ringChar (bar R)) := ringChar.charP _
  ringChar.eq_iff.mpr (charP_of_injective_ringHom
    (f := (liftEquiv e).toRingHom) (liftEquiv e).injective (ringChar (bar R)))

end OrdinaryGeometry.Models
end
end

/- ModelTransport -/
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Models

variable {R S : Type} [CommRing R] [CommRing S]

theorem abelian_pb {g : ℕ} {M : Over (Base R)} [GrpObj M]
    (h : Abelian g M) (f : Base S ⟶ Base R) : Abelian g (pb f M) :=
  letI : IsProper M.hom := h.1
  letI : GeometricallyConnected M.hom := h.2.2.1
  letI : IsCommMonObj M := h.2.2.2
  ⟨show IsProper (pullback.snd M.hom f) from inferInstance,
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback
      (standard f M).cartesian h.2.1,
    show GeometricallyConnected (pullback.snd M.hom f) from inferInstance,
    ((Over.pullback f).mapCommMon.obj (.mk M)).comm⟩

def precompose {B : Scheme.{0}} {X Y : Over B} (e : X ≅ Y) (M : Over B) [GrpObj M] :
    (X ⟶ M) ≃* (Y ⟶ M) where
  toFun x := e.inv ≫ x
  invFun y := e.hom ≫ y
  left_inv x := e.hom_inv_id_assoc x
  right_inv y := e.inv_hom_id_assoc y
  map_mul' _ _ := MonObj.comp_mul _ _ _

theorem torsion_card {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    Nat.card {x : G // x ^ p = 1} = Nat.card {y : H // y ^ p = 1} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x =>
    show x ^ p = 1 ↔ e x ^ p = 1 from by rw [← map_pow, e.map_eq_one_iff])

variable [IsLocalRing R] [IsLocalRing S]

def pointTransport (e : R ≃+* S) (M : Over (Base R)) [GrpObj M] :
    (Over.mk (specialization S) ⟶ pb (specIso e).hom M) ≃*
      (Over.mk (specialization R) ⟶ M) :=
  ((standard (specIso e).hom M).points (Over.mk (specialization S))).trans
    (precompose (pointIso e) M)

end OrdinaryGeometry.Models
end
end

/- ModelReduction -/
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Models

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]

theorem over_valuation {v : FinitePlace L} {g : ℕ} {A : Over (Base K)} [GrpObj A]
    {Y : Over (Base L)} [GrpObj Y] {a : Y.left ⟶ A.left}
    {M : Over (Base (valuationRing v))} [GrpObj M]
    {m : Y.left ⟶ M.left}
    (genericA : Square (Spec.map (CommRingCat.ofHom (algebraMap K L))) A Y a)
    (genericM : Square (Spec.map (CommRingCat.ofHom (valuationRing v).subtype)) M Y m)
    (abelian : Abelian g M)
    (ord : let p := ringChar (bar (valuationRing v))
           Nat.card {x : Over.mk (specialization (valuationRing v)) ⟶ M // x ^ p = 1} = p ^ g) :
    v ∈ goodOrdinary (L := L) g A :=
  let ⟨e,he⟩ := valuation_localization v
  let f := (specIso e.symm).hom
  let N := pb f M
  have eqWitness : generic v ≫ f = Spec.map (CommRingCat.ofHom (valuationRing v).subtype) :=
    have fun_eq : ((valuationRing v).subtype.comp e.toRingHom).comp e.symm.toRingHom =
        (valuationRing v).subtype :=
      RingHom.ext fun x => congrArg (valuationRing v).subtype (e.apply_symm_apply x)
    by
      unfold generic
      change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← he, fun_eq]
  have first := (standard f M).compose (standard (generic v) N)
  have ex : ExtendsOver A v N :=
    have m' : Square (generic v ≫ f) M Y m := by rw [eqWitness]; exact genericM
    let ⟨b,hb⟩ := m'.compare genericA
    letI := hb
    letI := first.groupIso
    ⟨first.iso ≪≫ b, show IsMonHom (first.iso.hom ≫ b.hom) from inferInstance⟩
  have atV : OrdinaryAt v g N :=
    have cnt := torsion_card (pointTransport e.symm M) (ringChar (bar (DVR v)))
    cnt.trans (by rw [bar_char e.symm]; exact ord)
  ⟨N, inferInstance, abelian_pb abelian f, ex, atV⟩

end OrdinaryGeometry.Models
end
end

/- ExteriorValue -/
section
open Finset Polynomial
noncomputable section
namespace OrdinaryReduction.WeilData

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
  {n g p : ℕ} {P : ℤ[X]}

def exteriorValue (h : ℕ) (M : Matrix (Fin n) (Fin n) R) : R :=
  (-1)^h * M.charpoly.coeff (n-h)

theorem map_exteriorValue (φ : R →+* S) (h : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    φ (exteriorValue h M) = exteriorValue h (M.map φ) := by
  simp only [exteriorValue, Matrix.charpoly_map, coeff_map, map_mul, map_pow, map_neg, map_one]

theorem signed_vieta {Q : K[X]} (hm : Q.Monic) (hs : Q.Splits)
    (hn : Q.natDegree = n) {h : ℕ} (hh : h ≤ n) :
    (-1 : K)^h * Q.coeff (n-h) = Q.roots.esymm h :=
  have t := coeff_eq_esymm_roots_of_splits hs (show n-h ≤ Q.natDegree by omega)
  by
    rw [t, hn, tsub_tsub_cancel_of_le hh, hm.leadingCoeff, one_mul, ← mul_assoc,
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem exterior_aroots [Nontrivial R] [Algebra R K] [IsAlgClosed K] (M : Matrix (Fin n) (Fin n) R)
    {h : ℕ} (hh : h ≤ n) :
    algebraMap R K (exteriorValue h M) = (M.charpoly.aroots K).esymm h :=
  have deg : M.charpoly.natDegree = n := by simp
  by
    rw [map_exteriorValue, exteriorValue, Matrix.charpoly_map, aroots_def]
    exact signed_vieta ((Matrix.charpoly_monic M).map _) (IsAlgClosed.splits _)
      (((Matrix.charpoly_monic M).natDegree_map _).trans deg) hh

theorem label_power (L : Label g p P) (h k : ℕ) :
    ((P.aroots ℂ).map (· ^ k)).esymm h = (L.coefficient h k : ℂ) := by
  rw [← L.roots, Multiset.map_map, Finset.esymm_map_val, L.formula]
  rfl

open OrdinaryGeometry.Orbit in
def exteriorPolynomial (n h : ℕ) (R : Type) [CommRing R] :
    MvPolynomial (Index (Fin n)) R :=
  exteriorValue h (Matrix.of fun i j => MvPolynomial.X (true,i,j))

open OrdinaryGeometry.Orbit in
theorem eval_exteriorPolynomial {G : Type} [Group G]
    (M : G →* Matrix (Fin n) (Fin n) K) (h : ℕ) (σ : G) :
    MvPolynomial.eval (coords M σ) (exteriorPolynomial n h K) = exteriorValue h (M σ) :=
  by
    rw [exteriorPolynomial, map_exteriorValue]
    exact congrArg (exteriorValue h) (Matrix.ext fun i j => by simp [coords])

end OrdinaryReduction.WeilData
end
end

/- Translates -/
section
open Set
open scoped Pointwise
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R : Type} [Group G] [CommRing R]

def shift (a : G) : (G → R) →ₗ[R] (G → R) where
  toFun f x := f (x*a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_apply (a : G) (f : G → R) (x : G) : shift a f x = f (x*a) := rfl

theorem shift_mul (a b : G) (f : G → R) : shift (a*b) f = shift a (shift b f) :=
  funext fun x => congrArg f (mul_assoc x a b).symm

def lattice (f : G → R) : Submodule R (G → R) :=
  Submodule.span R (range fun a => shift a f)

theorem shift_mem (f : G → R) (a : G) : shift a f ∈ lattice f :=
  Submodule.subset_span (mem_range_self a)

theorem self_mem (f : G → R) : f ∈ lattice f :=
  have e : shift 1 f = f := funext fun x => congrArg f (mul_one x)
  by simpa only [e] using shift_mem f 1

theorem stable {f z : G → R} (a : G) (hz : z ∈ lattice f) :
    shift a z ∈ lattice f :=
  have le : lattice f ≤ (lattice f).comap (shift a) :=
    Submodule.span_le.mpr fun _ ⟨b,hb⟩ =>
      Submodule.mem_comap.mpr (by rw [← hb, ← shift_mul]; exact shift_mem _ _)
  le hz

variable [IsNoetherianRing R]

theorem finite_add {f z : G → R} (hf : (lattice f).FG) (hz : (lattice z).FG) :
    (lattice (f+z)).FG :=
  (hf.sup hz).of_le (Submodule.span_le.mpr fun _ ⟨a,ha⟩ =>
    ha ▸ (show shift a (f+z) ∈ lattice f ⊔ lattice z from
      by rw [map_add]; exact Submodule.add_mem_sup (shift_mem f a) (shift_mem z a)))

theorem finite_mul {f z : G → R} (hf : (lattice f).FG) (hz : (lattice z).FG) :
    (lattice (f*z)).FG :=
  (hf.mul hz).of_le (Submodule.span_le.mpr fun _ ⟨a,ha⟩ =>
    ha ▸ Submodule.mul_mem_mul (shift_mem f a) (shift_mem z a))

theorem finite_const (c : R) : (lattice (fun _ : G => c)).FG :=
  (Submodule.fg_span_singleton (R := R) (fun _ : G => c)).of_le
    (Submodule.span_le.mpr fun _ ⟨_,ha⟩ =>
      ha ▸ Submodule.subset_span (Set.mem_singleton _))

variable {ι : Type}

theorem finite_polynomial (P : MvPolynomial ι R) (v : G → ι → R)
    (hv : ∀ i, (lattice (fun a => v a i)).FG) :
    (lattice (fun a => MvPolynomial.eval (v a) P)).FG := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using! finite_const (G := G) c
  | add P Q hp hq => simpa only [map_add] using! finite_add hp hq
  | mul_X P i hp => simpa only [map_mul, MvPolynomial.eval_X] using! finite_mul hp (hv i)

end OrdinaryGeometry.Translates
end
end

/- MatrixTranslates -/
section
open Set Polynomial OrdinaryReduction.WeilData
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R : Type} [Group G] [CommRing R] {n h : ℕ}

theorem exterior_one (hh : h ≤ n) :
    exteriorValue h (1 : Matrix (Fin n) (Fin n) R) = (n.choose h : R) :=
  have t : X - 1 = (X : R[X]) + C (-1) := by simp [sub_eq_add_neg]
  by rw [exteriorValue, Matrix.charpoly_one, Fintype.card_fin, t, coeff_X_add_C_pow,
    tsub_tsub_cancel_of_le hh, Nat.choose_symm hh, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul]

theorem exterior_nonzero [CharZero R] (M : G →* Matrix (Fin n) (Fin n) R) (hh : h ≤ n) :
    exteriorValue h (M 1) ≠ 0 :=
  by rw [map_one, exterior_one hh]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hh).ne'

variable [IsNoetherianRing R]

theorem finite_entry (M : G →* Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (lattice (fun a => M a i j)).FG :=
  let v (k : Fin n) := fun a => M a i k
  have t (b : G) : shift b (fun a => M a i j) = ∑ k, M b k j • v k :=
    funext fun a => by
      rw [shift_apply, map_mul, Matrix.mul_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  (Submodule.fg_span (R := R) (finite_range v)).of_le
    (Submodule.span_le.mpr fun _ ⟨b,hb⟩ =>
      (t b).symm.trans hb ▸ Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k)))

theorem finite_exterior (M : G →* Matrix (Fin n) (Fin n) R) (h : ℕ) :
    (lattice (fun a => exteriorValue h (M a))).FG :=
  let v := fun a (i : Orbit.Index (Fin n)) => M a i.2.1 i.2.2
  have eqWitness (a : G) : MvPolynomial.eval (v a) (exteriorPolynomial n h R) =
      exteriorValue h (M a) :=
    by
      rw [exteriorPolynomial, map_exteriorValue]
      exact congrArg (exteriorValue h) (Matrix.ext fun i j => by simp [v])
  by
    simpa only [eqWitness] using finite_polynomial (exteriorPolynomial n h R) v
      (fun i => finite_entry M i.2.1 i.2.2)

end OrdinaryGeometry.Translates
end
end

/- CosetLattice -/
section
open Set
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R : Type} [Group G] [CommRing R] {H : Subgroup G}

def extend (H : Subgroup G) : (H → R) →ₗ[R] (G → R) where
  toFun z a := if h : a ∈ H then z ⟨a,h⟩ else 0
  map_add' x y := funext fun a => by by_cases h : a ∈ H <;> simp [h]
  map_smul' c x := funext fun a => by by_cases h : a ∈ H <;> simp [h]

def read (H : Subgroup G) (r : G) : (G → R) →ₗ[R] (H → R) where
  toFun z x := z (x.val * r⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_shift (r a : G) (f : H → R) :
    read H r (shift a (extend H f)) =
      if h : r⁻¹ * a ∈ H then shift (⟨r⁻¹*a,h⟩ : H) f else 0 :=
  funext fun x =>
    have hu : x.val * (r⁻¹ * a) ∈ H ↔ r⁻¹ * a ∈ H := H.mul_mem_cancel_left x.property
    by
      by_cases h : r⁻¹ * a ∈ H
      · simp only [read, extend, LinearMap.coe_mk, AddHom.coe_mk, shift_apply,
          mul_assoc, dite_eq_left h, dite_eq_left (hu.mpr h)]
        rfl
      · simp [read, shift_apply, extend, mul_assoc, h, hu]

theorem read_mem (r : G) {f : H → R} {z : G → R} (hz : z ∈ lattice (extend H f)) :
    read H r z ∈ lattice f :=
  have le : lattice (extend H f) ≤ (lattice f).comap (read H r) :=
    Submodule.span_le.mpr fun _ ⟨a,ha⟩ =>
      Submodule.mem_comap.mpr (by
        rw [← ha, read_shift]
        split
        · exact shift_mem _ _
        · exact Submodule.zero_mem _)
  le hz

theorem extend_shift (a : H) (f : H → R) :
    extend H (shift a f) = shift a.val (extend H f) :=
  funext fun x =>
    have hu : x * a.val ∈ H ↔ x ∈ H := H.mul_mem_cancel_right a.property
    by
      by_cases hx : x ∈ H
      · simp only [extend, LinearMap.coe_mk, AddHom.coe_mk, shift_apply, dite_eq_left hx,
          dite_eq_left (hu.mpr hx)]
        rfl
      · simp [shift_apply, extend, hx, hu]

theorem extend_mem {f z : H → R} (hz : z ∈ lattice f) :
    extend H z ∈ lattice (extend H f) :=
  have le : lattice f ≤ (lattice (extend H f)).comap (extend H) :=
    Submodule.span_le.mpr fun _ ⟨a,ha⟩ =>
      Submodule.mem_comap.mpr (by rw [← ha, extend_shift]; exact shift_mem _ _)
  le hz

end OrdinaryGeometry.Translates
end
end

/- Blocks -/
section
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R : Type} [Group G] [CommRing R] {H : Subgroup G}

def component (f : H → R) :
    lattice (extend H f) →ₗ[R] (G ⧸ H → lattice f) where
  toFun z i := ⟨read H i.out z.val, read_mem _ z.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_ext {x y : G → R}
    (h : ∀ i : G ⧸ H, read H i.out x = read H i.out y) : x = y :=
  funext fun a =>
    let i : G ⧸ H := QuotientGroup.mk a⁻¹
    have mem : a * i.out ∈ H :=
      by simpa only [inv_inv] using (QuotientGroup.eq.mp
        (show (QuotientGroup.mk a⁻¹ : G ⧸ H) = QuotientGroup.mk i.out from
          (QuotientGroup.out_eq' i).symm))
    have ht := congrFun (h i) ⟨a * i.out, mem⟩
    by simpa [read] using ht

theorem component_injective (f : H → R) : Function.Injective (component f) :=
  fun _ _ h => Subtype.ext (read_ext (H := H) fun i => congrArg Subtype.val (congrFun h i))

def block (i : G ⧸ H) (f : H → R) : lattice f →ₗ[R] lattice (extend H f) :=
  ((shift i.out).comp ((extend H).comp (lattice f).subtype)).codRestrict _
    (fun z => stable _ (extend_mem z.property))

theorem component_block (f : H → R) (i j : G ⧸ H) (z : lattice f) :
    component f (block i f z) j = if j = i then z else 0 :=
  have t : j.out⁻¹ * i.out ∈ H ↔ j = i :=
    by rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq']
  by
    refine Subtype.ext ?_
    change read H j.out (shift i.out (extend H z.val)) = _
    rw [read_shift]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, dite_eq_left (t.mpr rfl)]
      exact funext fun a => congrArg z.val (Subtype.ext (by simp))
    · rw [ite_eq_right h, dite_eq_right (mt t.mp h)]
      rfl

variable [Fintype (G ⧸ H)]

theorem component_surjective (f : H → R) : Function.Surjective (component f) :=
  fun z => ⟨∑ i, block i f (z i), funext fun j => by
    rw [map_sum, Finset.sum_apply]
    simp [component_block]⟩

def blocks (f : H → R) : lattice (extend H f) ≃ₗ[R] (G ⧸ H → lattice f) :=
  LinearEquiv.ofBijective (component f) ⟨component_injective f, component_surjective f⟩

end OrdinaryGeometry.Translates
end
end

/- TranslateAction -/
section
open Module Matrix Set
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R ι : Type} [Group G] [CommRing R] {f : G → R}

def translate (f : G → R) : G →* Module.End R (lattice f) where
  toFun a := ((shift a).comp (lattice f).subtype).codRestrict _ (fun z => stable a z.property)
  map_one' := LinearMap.ext fun z => Subtype.ext (funext fun x => congrArg z.val (mul_one x))
  map_mul' a b := LinearMap.ext fun z => Subtype.ext (shift_mul a b z.val)

def seed (f : G → R) : lattice f := ⟨f, self_mem f⟩

theorem cyclic (f : G → R) :
    Submodule.span R (range fun a => translate f a (seed f)) = ⊤ :=
  let U := Submodule.span R (range fun a => translate f a (seed f))
  have cov : lattice f ≤ U.map (lattice f).subtype :=
    Submodule.span_le.mpr fun _ ⟨a,ha⟩ =>
      ⟨_, Submodule.subset_span (mem_range_self a), ha⟩
  top_unique fun z _ =>
    let ⟨_, hz, eqWitness⟩ := cov z.property
    (show _ = z from Subtype.ext eqWitness) ▸ hz

variable [Fintype ι] [DecidableEq ι] (b : Basis ι R (lattice f))

def action : G →* Matrix ι ι R :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (translate f)

def column : ι → R := b.equivFun (seed f)

def row (x : G) : ι → R := fun i => (b i).val x

theorem act_repr (a : G) (z : lattice f) :
    action b a *ᵥ b.equivFun z = b.equivFun (translate f a z) :=
  LinearMap.toMatrix_mulVec_repr b b (translate f a) z

omit [DecidableEq ι] in
theorem evaluate (x : G) (z : lattice f) :
    row b x ⬝ᵥ b.equivFun z = z.val x :=
  have t := congrArg (fun y : lattice f => y.val x) (b.sum_equivFun z)
  by simpa only [dotProduct, row, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using t

theorem evaluate_action (x a : G) (z : lattice f) :
    (row b x ᵥ* action b a) ⬝ᵥ b.equivFun z = z.val (x*a) :=
  by rw [← dotProduct_mulVec, act_repr, evaluate]; rfl

theorem column_value (x a : G) :
    (row b x ᵥ* action b a) ⬝ᵥ column b = f (x*a) :=
  evaluate_action b x a (seed f)

theorem faithful (v : ι → R)
    (h : ∀ a : G, (row b 1 ᵥ* action b a) ⬝ᵥ v = 0) : v = 0 :=
  let ⟨z,e⟩ := b.equivFun.surjective v
  have hz : z = 0 := Subtype.ext (funext fun a =>
    by simpa only [← e, evaluate_action, one_mul] using! h a)
  e.symm.trans ((congrArg b.equivFun hz).trans (map_zero _))

end OrdinaryGeometry.Translates
end
end

/- ActionBasis -/
section
open Module Matrix Set
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R ι : Type} [Group G] [CommRing R] {f : G → R}
  [Fintype ι] [DecidableEq ι] (b : Basis ι R (lattice f))

theorem span_column :
    Submodule.span R (range fun a => action b a *ᵥ column b) = ⊤ :=
  have t := congrArg (Submodule.map b.equivFun.toLinearMap) (cyclic f)
  by
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range,
      ← Set.range_comp] at t
    simpa only [column, act_repr, Function.comp_def, LinearEquiv.coe_coe] using t

theorem row_translate (x a : G) : row b x ᵥ* action b a = row b (x*a) :=
  have h (v : ι → R) :
      (row b x ᵥ* action b a) ⬝ᵥ v = row b (x*a) ⬝ᵥ v :=
    let ⟨z,e⟩ := b.equivFun.surjective v
    by rw [← e, evaluate_action, evaluate]
  funext fun i => by simpa only [dotProduct_single_one] using h (Pi.single i 1)

omit [DecidableEq ι] in
theorem row_ne_zero (ne : f 1 ≠ 0) : row b 1 ≠ 0 :=
  fun eqWitness =>
    have t : row b 1 ⬝ᵥ column b = f 1 := evaluate b 1 (seed f)
    ne (t.symm.trans (by rw [eqWitness, zero_dotProduct]))

theorem act_trivial (u : G) (h : ∀ a z : G, f (a*u*z) = f (a*z)) :
    action b u = 1 :=
  have e : translate f u = 1 :=
    LinearMap.ext fun v =>
      have t : lattice f ≤ LinearMap.eqLocus (shift u) LinearMap.id :=
        Submodule.span_le.mpr fun _ ⟨z,hz⟩ => hz ▸
          show shift u (shift z f) = shift z f from funext fun a => h a z
      Subtype.ext (show shift u v.val = v.val from t v.property)
  by rw [action, MonoidHom.comp_apply, e, map_one]

end OrdinaryGeometry.Translates
end
end

/- ActionContinuous -/
section
open Module Matrix Set
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R ι : Type} [Group G] [CommRing R] {f : G → R}
  [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_lattice (c : Continuous f) (z : lattice f) : Continuous z.val :=
  let U : Submodule R (G → R) :=
    { carrier := {u | Continuous u}
      add_mem' := fun hx hy => Continuous.add hx hy
      zero_mem' := continuous_const
      smul_mem' := fun _ _ h => continuous_const.mul (show Continuous _ from h) }
  have le : lattice f ≤ U := Submodule.span_le.mpr fun _ ⟨a,ha⟩ =>
    ha ▸ show Continuous (shift a f) from c.comp (continuous_mul_const a)
  le z.property

variable [Fintype ι] (b : Basis ι R (lattice f))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem continuous_realize :
    Continuous (fun v : ι → R => (b.equivFun.symm v).val) :=
  have E (x : G) : (fun v : ι → R => (b.equivFun.symm v).val x) =
      fun v => row b x ⬝ᵥ v :=
    funext fun v => by simpa only [LinearEquiv.apply_symm_apply] using
      (evaluate b x (b.equivFun.symm v)).symm
  continuous_pi fun x =>
    (E x).symm ▸ show Continuous (fun v : ι → R => row b x ⬝ᵥ v) from
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

variable [T2Space R] [CompactSpace R]

theorem continuous_coordinates (c : Continuous f) (z : lattice f) :
    Continuous fun a => b.equivFun (translate f a z) :=
  have inj : Function.Injective (fun v : ι → R => (b.equivFun.symm v).val) :=
    fun _ _ h => b.equivFun.symm.injective (Subtype.ext h)
  have e := (continuous_realize b).isClosedEmbedding inj
  e.isEmbedding.continuous_iff.mpr (by
    simp only [Function.comp_def, LinearEquiv.symm_apply_apply]
    exact continuous_pi fun x => (continuous_lattice c z).comp (continuous_const.mul continuous_id))

theorem continuous_action [DecidableEq ι] (c : Continuous f) : Continuous (action b) :=
  continuous_matrix fun i j =>
    have e : (fun a => action b a i j) =
        (fun a => b.equivFun (translate f a (b j)) i) :=
      funext fun a => LinearMap.toMatrixAlgEquiv_apply b (translate f a) i j
    by rw [e]; exact (continuous_apply i).comp (continuous_coordinates b c (b j))

end OrdinaryGeometry.Translates
end
end

/- ExteriorContinuous -/
section
open OrdinaryReduction.WeilData Set
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R : Type} [Group G] [CommRing R] {H : Subgroup G}
  [TopologicalSpace G] [TopologicalSpace R]

theorem continuous_extend (hH : IsClopen (H : Set G)) {f : H → R} (c : Continuous f) :
    Continuous (extend H f) :=
  have t : ContinuousOn (extend H f) (H : Set G) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (show Continuous (fun x : H => extend H f x.val) from
        have e : (fun x : H => extend H f x.val) = f :=
          funext fun x => dite_eq_left x.property
        by rw [e]; exact c)
  have w : ContinuousOn (extend H f) (H : Set G)ᶜ :=
    (continuousOn_const (c := (0 : R))).congr fun a ha =>
      show extend H f a = 0 from dite_eq_right (show a ∉ H from ha)
  continuousOn_univ.mp
    (by simpa only [union_compl_self] using t.union_of_isClosed w hH.1 hH.2.isClosed_compl)

theorem continuous_exterior [IsTopologicalRing R] {n : ℕ}
    (M : G →* Matrix (Fin n) (Fin n) R) (c : ∀ i j, Continuous fun a => M a i j) (h : ℕ) :
    Continuous (fun a => exteriorValue h (M a)) :=
  let v := fun a (i : Orbit.Index (Fin n)) => M a i.2.1 i.2.2
  have eqWitness (a : G) : MvPolynomial.eval (v a) (exteriorPolynomial n h R) =
      exteriorValue h (M a) :=
    by
      rw [exteriorPolynomial, map_exteriorValue]
      exact congrArg (exteriorValue h) (Matrix.ext fun i j => by simp [v])
  have cv : Continuous v := continuous_pi fun i => c i.2.1 i.2.2
  by simpa only [Function.comp_def, eqWitness] using (exteriorPolynomial n h R).continuous_eval.comp cv

end OrdinaryGeometry.Translates
end
end

/- BlockBasis -/
section
open Module
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R ι : Type} [Group G] [CommRing R] {H : Subgroup G} {f : H → R}
  [Fintype (G ⧸ H)]

def blockBasis (b : Basis ι R (lattice f)) :
    Basis ((G ⧸ H) × ι) R (lattice (extend H f)) :=
  ((Pi.basis fun _ : G ⧸ H => b).reindex (Equiv.sigmaEquivProd _ _)).map (blocks f).symm

theorem blockBasis_eval (b : Basis ι R (lattice f)) (i : G ⧸ H) (j : ι) :
    blockBasis b (i,j) = block i f (b j) :=
  have t : blocks f (block i f (b j)) = Pi.single i (b j) :=
    funext fun a => by
      change component f _ a = _
      rw [component_block]
      by_cases h : a = i
      · subst a; simp
      · simp [h]
  (blocks f).injective (by
    rw [t, blockBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Basis.reindex_apply]
    exact Pi.basis_apply (fun _ : G ⧸ H => b) ⟨i,j⟩)

theorem blockBasis_zero (b : Basis ι R (lattice f)) (i : G ⧸ H) (j : ι) (a : G)
    (ne : QuotientGroup.mk a⁻¹ ≠ i) : (blockBasis b (i,j)).val a = 0 :=
  have h : a * i.out ∉ H := fun ha => ne
    ((QuotientGroup.eq.mpr (by rw [inv_inv]; exact ha)).trans (QuotientGroup.out_eq' i))
  by
    rw [blockBasis_eval]
    exact (show extend H (b j).val (a * i.out) = 0 from dite_eq_right h)

omit [Fintype (G ⧸ H)] in
theorem finite_basis [IsDomain R] [IsPrincipalIdealRing R] (fg : (lattice f).FG) :
    ∃ n : ℕ, Nonempty (Basis (Fin n) R (lattice f)) :=
  letI : Module.Finite R (lattice f) := Module.Finite.iff_fg.mpr fg
  ⟨_, ⟨Module.finBasis R (lattice f)⟩⟩

end OrdinaryGeometry.Translates
end
end

/- TranslateKernel -/
section
open Module Matrix OrdinaryReduction.WeilData
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R ι : Type} [Group G] [CommRing R] {H : Subgroup G} {n : ℕ}

def character (M : H →* Matrix (Fin n) (Fin n) R) (h : ℕ) : G → R :=
  extend H (fun a => exteriorValue h (M a))

theorem character_on (M : H →* Matrix (Fin n) (Fin n) R) (h : ℕ) (a : H) :
    character M h a.val = exteriorValue h (M a) :=
  dite_eq_left a.property

theorem character_off (M : H →* Matrix (Fin n) (Fin n) R) (h : ℕ)
    (a : G) (ha : a ∉ H) : character M h a = 0 :=
  dite_eq_right ha

theorem character_shift_on (M : H →* Matrix (Fin n) (Fin n) R) (h : ℕ)
    (a w : H) (hw : M w = 1) :
    character M h (a*w).val = character M h a.val := by
  rw [character_on, character_on, map_mul, hw, mul_one]

theorem character_shift (M : H →* Matrix (Fin n) (Fin n) R) (h : ℕ)
    (a : G) (w : H) (hw : M w = 1) :
    character M h (a*w.val) = character M h a :=
  if ha : a ∈ H then
    character_shift_on M h ⟨a,ha⟩ w hw
  else
    (character_off M h (a*w.val) (mt (H.mul_mem_cancel_right w.property).mp ha)).trans
      (character_off M h a ha).symm

theorem action_kernel [Fintype ι] [DecidableEq ι]
    (M : H →* Matrix (Fin n) (Fin n) R) (h : ℕ) (b : Basis ι R (lattice (character M h)))
    (u : G) (good : ∀ a : G, ∃ w : H, w.val = a⁻¹*u*a ∧ M w = 1) :
    action b u = 1 :=
  act_trivial b u fun a z =>
    let ⟨w, hw, one⟩ := good z
    have t : a*u*z = (a*z)*w.val := by rw [hw]; group
    (congrArg (character M h) t).trans (character_shift M h _ w one)

theorem character_continuous [TopologicalSpace G] [TopologicalSpace R]
    [IsTopologicalRing R] (M : H →* Matrix (Fin n) (Fin n) R) (h : ℕ)
    (hop : IsClopen (H : Set G)) (c : ∀ i j, Continuous fun a => M a i j) :
    Continuous (character M h) :=
  continuous_extend hop (continuous_exterior M c h)

end OrdinaryGeometry.Translates
end
end

/- CoefficientBound -/
section
open Finset Polynomial
noncomputable section
namespace OrdinaryReduction.WeilData

variable {g p h : ℕ} {P : ℤ[X]}

theorem Label.coefficient_bound (L : Label g p P) (h : ℕ) :
    |(L.coefficient h 1 : ℝ)| ≤ (p : ℝ) ^ (2*g+h) :=
  have hp : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr L.hp.two_le
  have le (i : Fin (2*g)) : ‖L.a i‖ ≤ p :=
    le_of_not_gt fun gt => by nlinarith [L.weight i]
  let I := (univ : Finset (Fin (2*g))).powersetCard h
  have bound (s) (hs : s ∈ I) : ‖∏ i ∈ s, L.a i ^ 1‖ ≤ (p : ℝ)^h :=
    calc
      _ = ∏ i ∈ s, ‖L.a i‖ := by simp only [norm_prod, pow_one]
      _ ≤ ∏ _i ∈ s, (p : ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => le i)
      _ = _ := by rw [prod_const, (mem_powersetCard.mp hs).2]
  have cnt : (I.card : ℝ) ≤ (p : ℝ)^(2*g) :=
    have sub : I ⊆ (univ : Finset (Fin (2*g))).powerset :=
      fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1
    have hc : I.card ≤ 2 ^ (2*g) :=
      by simpa only [card_powerset, card_univ, Fintype.card_fin] using card_le_card sub
    (Nat.cast_le.mpr hc).trans
      (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_le_pow_left₀ (by norm_num) hp _)
  calc
    _ = ‖(L.coefficient h 1 : ℂ)‖ := by simp
    _ = ‖∑ s ∈ I, ∏ i ∈ s, L.a i ^ 1‖ := by rw [L.formula]
    _ ≤ ∑ _s ∈ I, (p : ℝ)^h := (norm_sum_le _ _).trans (sum_le_sum bound)
    _ = I.card * (p : ℝ)^h := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right cnt (by positivity)

end OrdinaryReduction.WeilData
end
end

/- TwistReading -/
section
open Module Matrix OrdinaryReduction.WeilData
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R ι : Type} [Group G] [CommRing R] {H : Subgroup G} {n : ℕ}
  [Fintype ι] [DecidableEq ι] (M : H →* Matrix (Fin n) (Fin n) R) (h : ℕ)
  (b : Basis ι R (lattice (character M h)))

def twist (χ : G →* Rˣ) (a : G) : ι → R := (↑(χ a)⁻¹ : R) • row b a

def gateColumn (χ : G →* Rˣ) (a : G) : ι → R :=
  (↑(χ a)⁻¹ : R) • (action b a *ᵥ column b)

theorem reading (χ : G →* Rˣ) (a z : G) :
    twist M h b χ a ⬝ᵥ gateColumn M h b χ z =
      (↑(χ (a*z))⁻¹ : R) * character M h (a*z) := by
  rw [twist, gateColumn, smul_dotProduct, dotProduct_smul, dotProduct_mulVec,
    column_value, smul_eq_mul, smul_eq_mul, map_mul, _root_.mul_inv_rev, Units.val_mul,
    mul_comm (↑(χ z)⁻¹ : R) (↑(χ a)⁻¹ : R), mul_assoc]

theorem reading_on (χ : G →* Rˣ) (a z : H) :
    twist M h b χ a.val ⬝ᵥ gateColumn M h b χ z.val =
      (↑(χ (a.val*z.val))⁻¹ : R) * exteriorValue h (M (a*z)) :=
  (reading M h b χ _ _).trans (congrArg (_ * ·) (character_on M h (a*z)))

theorem reading_power (χ : G →* Rˣ) (a : H) (k : ℕ) :
    twist M h b χ a.val ⬝ᵥ gateColumn M h b χ (a.val^k) =
      (↑((χ a.val)⁻¹) : R)^(k+1) * exteriorValue h (M a ^ (k+1)) :=
  have t := reading_on M h b χ a (a^k)
  by simpa only [Subgroup.coe_pow, ← pow_succ', map_pow, ← inv_pow, Units.val_pow_eq_pow_val] using t

omit [DecidableEq ι] in
theorem single_type [IsDomain R] [CharZero R] (hh : h ≤ n) :
    LinearIndependent R (fun _ : Fin 1 => row b 1) :=
  have t : character M h 1 = exteriorValue h (M 1) := character_on M h 1
  linearIndependent_unique_iff.mpr (row_ne_zero b (t.trans_ne (exterior_nonzero M hh)))

end OrdinaryGeometry.Translates
end
end

/- RampExchange -/
section
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives
noncomputable section
namespace OrdinaryReduction

variable {L : Lin} [World L] [Sheaves L] [Places L]

/-- A hiding estimate valid at every order can be combined with any
positive order of ramp distance. The exchange parameter may depend on Y. -/
theorem hidden_exchange (v : L.Place) {a B C : ℝ} (ha : 0 < a) (hB : 0 < B)
    (y Y P : L.SubspaceFlag) (hy : ‖y‖ ≤ 1)
    (hP : ∀ t : ℝ, 0 < t → response v t P y ≤ C) :
    response v a y Y ≤ C + rampDist v B Y P :=
  le_of_forall_pos_le_add fun δ hδ =>
    let ε := min (B/a) ((2*δ)/(‖Y‖^2+1))
    have ep : 0 < ε := lt_min (div_pos hB ha) (by positivity)
    have le : ε*a ≤ B := (le_div_iff₀ ha).mp (min_le_left _ _)
    have sm : ε * (‖Y‖^2+1) ≤ 2*δ :=
      (le_div_iff₀ (by positivity : 0 < ‖Y‖^2+1)).mp (min_le_right _ _)
    have ea := mul_pos ep ha
    have d := (le_of_abs_le (abs_rampPairing_sub_left v (ε*a) Y P y)).trans
      ((mul_le_of_le_one_right (rampDist_nonneg v (ε*a) Y P) hy).trans
        (rampDist_mono v Y P ea le))
    by linarith [rampPairing_exchange v y Y ha ep, hP _ ea]

end OrdinaryReduction
end
end

/- GridStep -/
section
namespace OrdinaryReduction.Grid

variable {p k : ℕ} {j : ℤ}

theorem gcd_step (hp : p.Prime) (hj : ¬ (p : ℤ)^k ∣ j) :
    Int.gcd j ((p : ℤ)^k) ∣ p^(k-1) :=
  have t : Int.gcd j ((p : ℤ)^k) ∣ p^k :=
    Int.natCast_dvd_natCast.mp (by rw [Int.natCast_pow]; exact Int.gcd_dvd_right _ _)
  let ⟨r,hr,e⟩ := (Nat.dvd_prime_pow hp).mp t
  have ne : r ≠ k := fun er =>
    hj (by simpa only [e, er, Int.natCast_pow] using Int.gcd_dvd_left j ((p : ℤ)^k))
  e.symm ▸ pow_dvd_pow p (show r ≤ k-1 by omega)

/-- Even before reducing the denominator, the cyclic orbit contains
every point of the p-grid. Use a representative bounded by p^k. -/
theorem convolve (hp : p.Prime) (hj : ¬ (p : ℤ)^k ∣ j) (q : ℤ) :
    ∃ (m : ℕ) (u : ℤ), m < p^k ∧
      (m : ℤ)*j = q*(p : ℤ)^(k-1) + u*(p : ℤ)^k :=
  let ⟨x,y,h⟩ := Int.gcd_dvd_iff.mp (gcd_step hp hj)
  have he : (p : ℤ)^(k-1) = j*x + (p : ℤ)^k*y := by simpa only [Int.natCast_pow] using h
  let d := (p : ℤ)^k
  have hd : 0 < d := pow_pos (Int.natCast_pos.mpr hp.pos) _
  let m := q*x % d
  have eqWitness : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  have e : (m.toNat : ℤ) = q*x - d*(q*x/d) := eqWitness.trans (Int.emod_def _ _)
  have b : m.toNat < p^k :=
    Int.ofNat_lt.mp (by rw [eqWitness, Int.natCast_pow]; exact Int.emod_lt_of_pos _ hd)
  ⟨m.toNat, -(q*y+(q*x/d)*j), b, by rw [he,e]; dsimp [d]; ring⟩

end OrdinaryReduction.Grid
end

/- GridEstimate -/
section
noncomputable section
namespace OrdinaryReduction.Grid

variable {p k L : ℕ} {a b j : ℤ}

theorem obstruction (e : (p : ℤ)^k * b = a + j*L) (ha : ¬ (p : ℤ)^k ∣ a) :
    ¬ (p : ℤ)^k ∣ j :=
  fun hj => ha (by rw [show a = (p : ℤ)^k * b - j*L by linarith]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hj _))

theorem identity (hp : p.Prime) (hk : k ≠ 0) (hL : 0 < L)
    (e : (p : ℤ)^k * b = a + j*L) {m : ℕ} {q u : ℤ}
    (t : (m : ℤ)*j = q*(p : ℤ)^(k-1) + u*(p : ℤ)^k) :
    m * ((b : ℝ) / L) - u = q / (p : ℝ) + (m : ℝ)*a / (p^k * (L : ℝ)) :=
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have E : (p : ℝ)^k * b = a + j*L := by exact_mod_cast e
  have T : (m : ℝ)*j = q*(p : ℝ)^(k-1) + u*(p : ℝ)^k := by exact_mod_cast t
  have P : (p : ℝ)^(k-1) * p = p^k :=
    by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
  by
    field_simp
    linear_combination (m:ℝ) * (p:ℝ) * E + (p:ℝ) * (L:ℝ) * T + (q:ℝ) * (L:ℝ) * P

theorem floor_grid (hp : 0 < p) (x : ℝ) :
    |(⌊x * p⌋ : ℝ) / p - x| ≤ 1 / p :=
  have pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  by
    rw [div_sub' pos.ne', abs_div, abs_of_pos pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [Int.lt_floor_add_one (x*p)], by linarith [Int.floor_le (x*p)]⟩) pos.le

theorem approximate (hp : p.Prime) (hk : k ≠ 0) (hL : 0 < L)
    (e : (p : ℤ)^k * b = a + j*L) (ha : ¬ (p : ℤ)^k ∣ a) (x : ℝ) :
    ∃ (m : ℕ) (u : ℤ), m < p^k ∧
      |m * ((b : ℝ) / L) - u - x| ≤ 1 / p + |(a : ℝ)| / L :=
  let q := ⌊x * p⌋
  let ⟨m,u,small,t⟩ := convolve hp (obstruction e ha) q
  have E := identity hp hk hL e t
  have ml : (m : ℝ) ≤ p^k := by exact_mod_cast small.le
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have Lp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have err : |(m : ℝ)*a / (p^k * (L : ℝ))| ≤ |(a : ℝ)| / L :=
    by
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),
        abs_of_pos (mul_pos (pow_pos pp k) Lp), div_le_div_iff₀ (by positivity) Lp]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ml (abs_nonneg _))
        Lp.le).trans_eq (by ring)
  ⟨m,u,small, by
    rw [E, add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (floor_grid hp.pos x) err)⟩

end OrdinaryReduction.Grid
end
end

/- TateLevels -/
section
open MainClauses.AbelianCuspForms
noncomputable section
namespace OrdinaryGeometry.Lattice

variable {p d : ℕ} [Fact p.Prime] {M : Type} [Group M]

def red (n : ℕ) (u : Fin d → ℤ_[p]) : Fin d → ZMod (p^n) :=
  PadicInt.toZModPow n ∘ u

def rep (p : ℕ) [Fact p.Prime] (n : ℕ) (x : Fin d → ZMod (p^n)) : Fin d → ℤ_[p] :=
  fun i => (x i).val

theorem red_rep (n : ℕ) (x : Fin d → ZMod (p^n)) :
    red n (rep p n x) = x :=
  funext fun i =>
    (map_natCast (PadicInt.toZModPow (p := p) n) (x i).val).trans
      (ZMod.natCast_zmod_val _)

def pt (S : Coord p d M) (n : ℕ) (u : Fin d → ℤ_[p]) : M :=
  S.p (.ofAdd fun i => (u i : ℚ_[p]) / (p : ℚ_[p])^n)

theorem pt_eq (S : Coord p d M) (n : ℕ) (u w : Fin d → ℤ_[p]) :
    pt S n u = pt S n w ↔ red n u = red n w :=
  have nz : (p : ℚ_[p])^n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  by
    rw [pt, pt, TateLatticeCoordinates.p_eq_iff, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [red, Function.comp_apply]
    rw [← sub_div, ← PadicInt.coe_sub, ← sub_eq_zero, ← map_sub,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    constructor
    · exact fun h => ⟨⟨_, h⟩, Subtype.ext (mul_div_cancel₀ _ nz).symm⟩
    · rintro ⟨v, hv⟩
      rw [hv, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
        mul_div_cancel_left₀ _ nz]
      exact v.2

theorem pt_pow (S : Coord p d M) (n : ℕ) (u : Fin d → ℤ_[p]) :
    pt S n u ^ p^n = 1 :=
  have nz : (p : ℚ_[p])^n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  by
    rw [pt, ← map_pow, ← ofAdd_nsmul, S.ker]
    intro i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ nz]
    exact (u i).2

def level (S : Coord p d M) (n : ℕ)
    (hc : Nat.card {y : M // y ^ p^n = 1} = (p^n)^d) :
    (Fin d → ZMod (p^n)) ≃ {y : M // y ^ p^n = 1} :=
  let f : (Fin d → ZMod (p^n)) → {y : M // y ^ p^n = 1} :=
    fun a => ⟨pt S n (rep p n a), pt_pow _ _ _⟩
  letI : Finite {y : M // y ^ p^n = 1} :=
    Nat.finite_of_card_ne_zero (hc.trans_ne
      (pow_ne_zero d (pow_ne_zero n (Fact.out : p.Prime).ne_zero)))
  have inj : Function.Injective f :=
    fun a b h =>
      have e := (pt_eq S n (rep p n a) (rep p n b)).mp (congrArg Subtype.val h)
      by simpa only [red_rep] using e
  Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, hc]⟩)

theorem level_red (S : Coord p d M) (n : ℕ)
    (hc : Nat.card {y : M // y ^ p^n = 1} = (p^n)^d)
    (u : Fin d → ℤ_[p]) : (level S n hc (red n u)).val = pt S n u :=
  (pt_eq S n (rep p n (red n u)) u).mpr (red_rep n _)

end OrdinaryGeometry.Lattice
end
end

/- TateCompat -/
section
open MainClauses.AbelianCuspForms Matrix
noncomputable section
namespace OrdinaryGeometry.Lattice

variable {p d : ℕ} [Fact p.Prime] {M : Type} [Group M]

theorem pt_add (S : Coord p d M) (n : ℕ) (u w : Fin d → ℤ_[p]) :
    pt S n (u + w) = pt S n u * pt S n w := by
  unfold pt
  rw [← map_mul, ← ofAdd_add]
  apply congrArg (fun z => S.p (.ofAdd z))
  funext i
  simp [add_div]

theorem pt_step (S : Coord p d M) (n : ℕ) (u : Fin d → ℤ_[p]) :
    pt S (n+1) u ^ p = pt S n u :=
  have nz : (p : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by
    unfold pt
    rw [← map_pow, ← ofAdd_nsmul]
    apply congrArg (fun z => S.p (.ofAdd z))
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, pow_succ]
    field_simp

theorem pt_action (S : Coord p d M) (n : ℕ) (u : Fin d → ℤ_[p]) (φ : M → M)
    (A : Matrix (Fin d) (Fin d) ℤ_[p])
    (h : S.Induces S φ (A.map (algebraMap ℤ_[p] ℚ_[p]))) :
    φ (pt S n u) = pt S n (A *ᵥ u) :=
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let c : ℚ_[p] := (p : ℚ_[p]) ^ n
  have e (w : Fin d → ℤ_[p]) :
      (fun i => (w i : ℚ_[p]) / c) = c⁻¹ • (ι ∘ w) :=
    funext fun i => by simp [ι, div_eq_mul_inv, mul_comm]
  by
    unfold pt
    rw [← h]
    apply congrArg (fun z => S.p (.ofAdd z))
    rw [e u, e (A *ᵥ u), mulVec_smul]
    exact congrArg (fun z => c⁻¹ • z) (funext fun i => (RingHom.map_mulVec ι A u i).symm)

end OrdinaryGeometry.Lattice
end
end

/- TateMatrix -/
section
open CategoryTheory AlgebraicGeometry NumberField Matrix
open MainClauses.AbelianCuspForms
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Lattice

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] {g : ℕ} {B : AbelianVariety F}

structure Data (B : AbelianVariety F) (g : ℕ) where
  S : Coord 101 (2*g) B.BarPt
  ρ : AutOver F →* GL (Fin (2*g)) ℚ_[101]
  continuous : Continuous ρ
  gal (σ : AutOver F) (x : Fin (2*g) → ℚ_[101]) :
    S.p (.ofAdd ((ρ σ).val *ᵥ x)) =
      onSource σ ≫ S.p (.ofAdd x)

theorem data_of_coord [NumberField F] (S : Coord 101 (2*g) B.BarPt) : Nonempty (Data B g) :=
  let ⟨ρ, hc, hgal⟩ := galois F 101 (2*g) B S
  ⟨⟨S, ρ, hc, fun σ x => Over.OverMorphism.ext (hgal σ x)⟩⟩

variable (D : Data B g)

def Data.tate : Tate 101 B :=
  ⟨2*g, D.ρ, D.S.p, D.S.ker, D.S.range,
    fun σ x => congrArg Over.Hom.left (D.gal σ x)⟩

theorem Data.bounded (σ : AutOver F) :
    ∀ i j, ‖(D.ρ σ).val i j‖ ≤ 1 :=
  (MainClauses.AbelianCuspForms.lift 101 _ _ _ _ D.S D.S
    (TateLatticeCoordinates.act B σ)).2.1 (D.ρ σ).val (D.gal σ)

def Data.integral (σ : AutOver F) : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[101] :=
  fun i j => ⟨(D.ρ σ).val i j, D.bounded σ i j⟩

def Data.matrix : AutOver F →* Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[101] :=
  let inc := algebraMap ℤ_[101] ℚ_[101]
  have hi : Function.Injective
      (fun X : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[101] => X.map inc) :=
    fun _ _ h => Matrix.ext fun i j =>
      Subtype.ext (congrArg (fun X => X i j) h)
  have he (σ) : (D.integral σ).map inc = (D.ρ σ).val := rfl
  { toFun := D.integral
    map_one' := hi (by
      change (D.integral 1).map inc = inc.mapMatrix 1
      rw [he, map_one, map_one]
      rfl)
    map_mul' := fun σ τ => hi (by
      change (D.integral (σ * τ)).map inc =
        inc.mapMatrix (D.integral σ * D.integral τ)
      rw [he, map_mul, map_mul]
      rfl) }

theorem Data.matrix_cast (σ : AutOver F) :
    (D.matrix σ).map (algebraMap ℤ_[101] ℚ_[101]) = (D.ρ σ).val :=
  rfl

end OrdinaryGeometry.Lattice
end
end

/- TateRealization -/
section
open CategoryTheory AlgebraicGeometry NumberField Matrix
open MainClauses.AbelianCuspForms
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Lattice

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] {g : ℕ} {B : AbelianVariety F}

def TorsionCount (B : AbelianVariety F) (g : ℕ) :=
  ∀ n : ℕ, Nat.card {y : B.BarPt // y ^ (101^n : ℕ) = 1} = (101^n : ℕ)^(2*g)

theorem torsion_of_count [NumberField F] (ct : St_count) (hg : SmoothOfRelativeDimension g B.X.hom) :
    TorsionCount B g :=
  fun n => ct F (AlgebraicClosure F) (algebraMap F _) B g (101^n) hg
    (Nat.cast_ne_zero.mpr (pow_ne_zero n (by decide)))

variable (D : Data B g) (ct : TorsionCount B g)

def Data.coordinates : TateCoordinates B.X g where
  level n := level D.S n (ct n)
  matrix := D.matrix
  add n x y :=
    let u := rep 101 n x
    let w := rep 101 n y
    have hx : red n u = x := red_rep n x
    have hy : red n w = y := red_rep n y
    have hsum : red n (u + w) = red n u + red n w :=
      funext fun i => map_add (PadicInt.toZModPow n) (u i) (w i)
    by rw [← hx, ← hy, ← hsum, level_red, level_red, level_red, pt_add]
  compat n x :=
    let u := rep 101 (n+1) x
    have hx : red (n+1) u = x := red_rep _ _
    have ht : truncate n (red (n+1) u) = red n u :=
      funext fun i => DFunLike.congr_fun
        (PadicInt.zmod_cast_comp_toZModPow (p := 101)
          n (n+1) (Nat.le_succ n)) (u i)
    by rw [← hx, ht, level_red, level_red, pt_step]
  action σ n x :=
    let u := rep 101 n x
    have hx : red n u = x := red_rep _ _
    have hv : red n (D.matrix σ *ᵥ u) =
        (D.matrix σ).map (PadicInt.toZModPow n) *ᵥ red n u :=
      funext fun i => RingHom.map_mulVec (PadicInt.toZModPow n) (D.matrix σ) u i
    by
      rw [← hx, ← hv, level_red, level_red]
      exact pt_action D.S n u (fun y => onSource σ ≫ y) (D.matrix σ) (D.gal σ)

theorem Data.coordinates_continuous : (D.coordinates ct).EntriesContinuous :=
  have w : Continuous (fun σ => (D.ρ σ).val) :=
    Units.continuous_val.comp D.continuous
  fun i j => w.matrix_elem i j

end OrdinaryGeometry.Lattice
end
end

/- FrobProjection -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [CommRing R] [Algebra Ω R]
  {A : AbelianVariety k} {B : AbelianVariety Ω} {pr : B.X.left ⟶ A.X.left}
  {p : ℕ} [Fact p.Prime] [CharP R p]
  {π₀ : A.X ⟶ A.X} {π : B.X ⟶ B.X}

theorem projected_step (hB : IsBaseChange (algebraMap k Ω) A.X B.X pr)
    (power : IsPowerMap A π₀ p) (e : π.left ≫ pr = pr ≫ π₀.left)
    (x : specAlong (algebraMap Ω R) ⟶ B.X) :
    (x ≫ π).left ≫ pr = Spec.map (CommRingCat.ofHom (frobenius R p)) ≫ x.left ≫ pr :=
  let f := (algebraMap Ω R).comp (algebraMap k Ω)
  have he : x.left ≫ B.X.hom = Spec.map (CommRingCat.ofHom (algebraMap Ω R)) := Over.w x
  let z : specAlong f ⟶ A.X :=
    Over.homMk (x.left ≫ pr) (by
      change (x.left ≫ pr) ≫ A.X.hom = Spec.map _
      rw [Category.assoc, hB.isPullback.w, ← Category.assoc, he, ← Spec.map_comp]
      rfl)
  have t := power.2 R f (frobenius R p) (fun _ => rfl) z
  calc
    _ = (x.left ≫ pr) ≫ π₀.left := by rw [Over.comp_left, Category.assoc, e, Category.assoc]
    _ = _ := t

theorem projected_inj (hB : IsBaseChange (algebraMap k Ω) A.X B.X pr)
    (power : IsPowerMap A π₀ p) (e : π.left ≫ pr = pr ≫ π₀.left)
    [CharP Ω p] [IsAlgClosed Ω] :
    Function.Injective (fun y : B.Pt => y ≫ π) :=
  letI : IsIso (CommRingCat.ofHom (frobenius Ω p)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_frobenius Ω p)
  fun x y h =>
    hB.hom_ext ((cancel_epi (Spec.map (CommRingCat.ofHom (frobenius Ω p)))).mp
      ((projected_step hB power e x).symm.trans
        ((congrArg (fun z : B.Pt => z.left ≫ pr) h).trans (projected_step hB power e y))))

end OrdinaryGeometry.Fibre
end
end

/- FrobRigidity -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms
open OrdinaryReduction.KernelCount Function
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [CommRing R] [Algebra Ω R]
  {A : AbelianVariety k} {B : AbelianVariety Ω} {pr : B.X.left ⟶ A.X.left}
  {p : ℕ} [Fact p.Prime] [CharP R p]
  {π₀ : A.X ⟶ A.X} {π : B.X ⟶ B.X}

theorem origin (r : R →ₐ[Ω] Ω) :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫
      (1 : specAlong (algebraMap Ω R) ⟶ B.X).left = (1 : B.Pt).left :=
  let w : specAlong (algebraMap Ω Ω) ⟶ specAlong (algebraMap Ω R) :=
    Over.homMk (Spec.map (CommRingCat.ofHom r.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact r.commutes a)
  congrArg (fun z : B.Pt => z.left) (MonObj.comp_one (M := B.X) w)

theorem identity_periodic [IsLocalRing R] [Module.Finite Ω R] [IsAlgClosed Ω]
    (hB : IsBaseChange (algebraMap k Ω) A.X B.X pr)
    (power : IsPowerMap A π₀ p) (e : π.left ≫ pr = pr ≫ π₀.left)
    [IsMonHom π] (y : specAlong (algebraMap Ω R) ⟶ B.X) {d : ℕ}
    (hd : 0 < d) (fix : IsPeriodicPt (fun z => z ≫ π) d y)
    (red : ∀ r : R →ₐ[Ω] Ω, Spec.map (CommRingCat.ofHom r.toRingHom) ≫ y.left =
      (1 : B.Pt).left) :
    y = 1 :=
  let X := specAlong (algebraMap Ω R)
  let u := fun z : X ⟶ B.X => z ≫ π
  have one : IsFixedPt u 1 := MonObj.one_comp π
  periodic_unique (k := Ω) (p := p) u (fun z => z.left ≫ pr)
    (fun _ _ h => hB.hom_ext h) (projected_step hB power e) hd fix
    (one.iterate d) fun r =>
      by rw [← Category.assoc, ← Category.assoc, red, origin]

end OrdinaryGeometry.Fibre
end
end

/- ReductionOrdinary -/
section
open CategoryTheory AlgebraicGeometry NumberField MainClauses.AbelianCuspForms
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Models

theorem of_baseChange {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    {X : Over (Base R)} [GrpObj X] {Y : Over (Base S)} [GrpObj Y] {pr : Y.left ⟶ X.left}
    (h : IsBaseChange f X Y pr) : Square (Spec.map (CommRingCat.ofHom f)) X Y pr :=
  ⟨h.isPullback, h.mul⟩

theorem connected_integral {X Y : Scheme.{0}} (f : X ⟶ Y)
    [GeometricallyIntegral f] : GeometricallyConnected f :=
  ⟨fun _ _ y Z a b h =>
    letI : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral y a b h
    inferInstance⟩

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L] {g : ℕ}
    {B : AbelianVariety L} {v : FinitePlace L}

def fibreEquiv (D : Reduction B v g) :
    D.B.Pt ≃* (Over.mk (specialization (valuationRing v)) ⟶ D.𝒜.X) :=
  let both := base_change.2 _ _ _ _ _ _ _ _ _ _ D.special D.geometric
  (both.points (specAlong (algebraMap _ _)) _ (by
    change _ = Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ _
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])).choose

theorem good_of_reduction {A : AbelianVariety K} {a : B.X.left ⟶ A.X.left}
    (ha : IsBaseChange (algebraMap K L) A.X B.X a)
    (D : Reduction B v g) (comm : IsCommMonObj D.𝒜.X) {p : ℕ}
    (hc : CharP (bar (valuationRing v)) p)
    (ord : Nat.card {y : D.B.Pt // y ^ p = 1} = p ^ g) :
    v ∈ goodOrdinary (L := L) g A.X :=
  over_valuation (of_baseChange ha) (of_baseChange D.generic)
    ⟨D.𝒜.isProper, D.smooth, connected_integral _, comm⟩
    (by
      dsimp only
      rw [ringChar.eq_iff.mpr hc]
      exact (torsion_card (fibreEquiv D) p).symm.trans ord)

end OrdinaryGeometry.Models
end
end

/- FrobLength -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms
open OrdinaryReduction.KernelCount
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

variable {Ω R : Type} [Field Ω] [IsAlgClosed Ω] [CommRing R] [Algebra Ω R]
    [IsLocalRing R] [Module.Finite Ω R] {B : AbelianVariety Ω}

/-- A local subgroup mapping identically to the origin has length one.
Its immersion is mono, so the retraction through the closed point is the identity. -/
theorem length_one (y : specAlong (algebraMap Ω R) ⟶ B.X)
    (hy : IsSubgroupScheme B y.left) (e : y = 1) : Module.finrank Ω R = 1 :=
  let ⟨r⟩ := residue_retraction Ω R
  let a := algebraMap Ω R
  let v := a.comp r.toRingHom
  have t : Spec.map (CommRingCat.ofHom v) ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom a) :=
    have E : v.comp a = a := RingHom.ext fun x => congrArg a (r.commutes x)
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, E]
  let w : specAlong a ⟶ specAlong a := Over.homMk (Spec.map (CommRingCat.ofHom v)) t
  letI : IsClosedImmersion y.left := hy.1
  have H : w ≫ y = y := by rw [e, MonObj.comp_one]
  have same : Spec.map (CommRingCat.ofHom v) = 𝟙 (Spec (CommRingCat.of R)) :=
    (cancel_mono y.left).mp
      ((congrArg (fun z : specAlong a ⟶ B.X => z.left) H).trans (Category.id_comp _).symm)
  have he : CommRingCat.ofHom v = 𝟙 (CommRingCat.of R) :=
    Spec.map_injective (same.trans (Spec.map_id _).symm)
  have left : Function.LeftInverse a r :=
    fun x => congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of R => φ x) he
  have bij : Function.Bijective r := ⟨left.injective, fun x => ⟨a x, r.commutes x⟩⟩
  (AlgEquiv.ofBijective r bij).toLinearEquiv.finrank_eq.trans (Module.finrank_self Ω)

end OrdinaryGeometry.Fibre
end
end

/- TateAvailable -/
section
open CategoryTheory AlgebraicGeometry NumberField Matrix
open MainClauses.AbelianCuspForms
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Lattice

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {g : ℕ} (B : AbelianVariety F)

theorem data_available (ct : St_count) (hg : SmoothOfRelativeDimension g B.X.hom) :
    Nonempty (Data B g) :=
  let ⟨S⟩ := coord_exists 101 (2*g) B.BarPt
    (GoodReductionLemmas.comm_points B _) (torsion_of_count ct hg)
  data_of_coord S

theorem coordinates_available (ct : St_count) (hg : SmoothOfRelativeDimension g B.X.hom) :
    ∃ T : TateCoordinates B.X g, T.EntriesContinuous ∧
      ∃ D : Data B g, T = D.coordinates (torsion_of_count ct hg) :=
  let ⟨D⟩ := data_available B ct hg
  ⟨_, D.coordinates_continuous (torsion_of_count ct hg), D, rfl⟩

end OrdinaryGeometry.Lattice
end
end

/- FrobEval -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms
open OrdinaryReduction.KernelCount Function Polynomial Finset
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

variable {Ω : Type} [Field Ω] {B : AbelianVariety Ω} {π : B.X ⟶ B.X}

structure Eval (π : B.X ⟶ B.X) where
  ev : ℤ[X] → (B.X ⟶ B.X)
  one : ev 1 = 𝟙 B.X
  gen : ev X = π
  mon (G) : IsMonHom (ev G)
  add (G H) : ev (G+H) = ev G * ev H
  mul (G H) : ev (G*H) = ev G ≫ ev H

theorem eval_exists [IsCommMonObj B.X] [IsMonHom π] (ring : St_end_ring) :
    Nonempty (Eval (B := B) π) :=
  let ⟨ev,h1,hX,h⟩ := (ring Ω B.X B.X inferInstance).2.2 π inferInstance
  ⟨⟨ev,h1,hX,fun G => (h G 0).1,fun G H => (h G H).2.1,fun G H => (h G H).2.2⟩⟩

variable (E : Eval (B := B) π)

theorem Eval.zero : E.ev 0 = 1 :=
  have t := E.add 0 0
  mul_eq_left.mp (by simpa only [add_zero] using t.symm)

theorem Eval.iterate {T : Over (Spec (.of Ω))} (y : T ⟶ B.X) (n : ℕ) :
    y ≫ E.ev (X ^ n) = (fun z => z ≫ π)^[n] y := by
  induction n with
  | zero => rw [pow_zero, E.one, Category.comp_id, iterate_zero_apply]
  | succ n ih => rw [pow_succ, E.mul, E.gen, ← Category.assoc, ih, iterate_succ_apply']

theorem Eval.sum [IsCommMonObj B.X] {T : Over (Spec (.of Ω))}
    (y : T ⟶ B.X) (p m : ℕ) :
    y ≫ E.ev (kernelPoly p m) = ∏ i ∈ range p, (fun z => z ≫ π)^[m*i] y := by
  unfold kernelPoly
  induction p with
  | zero => rw [range_zero, sum_empty, E.zero, MonObj.comp_one, prod_empty]
  | succ p ih => rw [sum_range_succ, E.add, MonObj.comp_mul, ih, E.iterate, prod_range_succ]

theorem Eval.induced {ℓ n : ℕ} [Fact ℓ.Prime] (S : Coord ℓ n B.Pt)
    (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (h : S.Induces S (· ≫ π) F) (Q : ℤ[X]) :
    S.Induces S (· ≫ E.ev Q) (aeval F Q) :=
  EndomorphismCharpoly.induces_aeval B S π F h E.ev E.one E.gen E.add E.mul Q

end OrdinaryGeometry.Fibre
end
end

/- AbelianInput -/
section
open CategoryTheory AlgebraicGeometry NumberField MainClauses.AbelianCuspForms
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Lattice

variable {F : Type} [Field F] {g : ℕ} {A : Over (Base F)} [GrpObj A]

def asAV (h : Abelian g A) : AbelianVariety F :=
  letI : SmoothOfRelativeDimension g A.hom := h.2.1
  letI : Smooth A.hom := SmoothOfRelativeDimension.smooth g A.hom
  letI : GeometricallyConnected A.hom := h.2.2.1
  { X := A
    grp := inferInstance
    isProper := h.1
    geomIntegral := geometricallyIntegral_of_smooth_of_geometricallyConnected A.hom }

theorem input [NumberField F] (ct : St_count) (h : Abelian g A) :
    ∃ T : TateCoordinates A g, T.EntriesContinuous ∧
      ∃ D : Data (asAV h) g,
        T = D.coordinates (torsion_of_count ct (B := asAV h) h.2.1) :=
  coordinates_available (asAV h) ct h.2.1

end OrdinaryGeometry.Lattice
end
end

/- DegreePoints -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms
open EndomorphismCharpoly FiniteSubgroupRank
open scoped MonObj Classical
noncomputable section
namespace OrdinaryGeometry.Fibre

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {B : AbelianVariety Ω}

/-- Compare the degree with the point count when every local subgroup
of the kernel is supported at the identity with trivial tautological point. -/
theorem degree_points (α : B.X ⟶ B.X) [IsMonHom α]
    (rigid : ∀ (R : Type) [CommRing R] [IsLocalRing R] [Algebra Ω R] [Module.Finite Ω R]
      (y : specAlong (algebraMap Ω R) ⟶ B.X), IsSubgroupScheme B y.left →
      y ≫ α = 1 → y = 1)
    (ne : B.deg α ≠ 0) :
    Nat.card (onPoints B α (specAlong (algebraMap Ω Ω))).ker = B.deg α :=
  let u := onPoints B α (specAlong (algebraMap Ω Ω))
  have hf : IsFinite (AbelianVariety.kerStr α) :=
    Classical.byContradiction fun no => ne (by rw [AbelianVariety.deg, ite_eq_right no])
  have hg : IsFinite (kerι B α ≫ B.X.hom) := by rwa [kerι_hom]
  let ⟨R,_,_,_,_,y,i,hi,_,hy,_,hr⟩ :=
    rank_local Ω B _ _ (isSubgroupScheme B α) hg
  have one := rigid R y hy ((mem_ker B α _ y).mp ⟨i,hi⟩)
  have dim := length_one y hy one
  let e : {x : B.Pt // ∃ t, t ≫ kerι B α = x.left} ≃ u.ker :=
    Equiv.subtypeEquivRight fun x => mem_ker B α _ x
  by
    rw [schemeRank, kerι_hom, dim, mul_one, Nat.card_congr e] at hr
    rw [AbelianVariety.deg, ite_eq_left hf]
    exact hr.symm

end OrdinaryGeometry.Fibre
end
end

/- GeometricCount -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms
open EndomorphismCharpoly FiniteSubgroupRank
open OrdinaryReduction.KernelCount OrdinaryReduction.WeilData Function Polynomial
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {A : AbelianVariety k} {B : AbelianVariety Ω} {pr : B.X.left ⟶ A.X.left}
    {π₀ : A.X ⟶ A.X} {π : B.X ⟶ B.X} [IsMonHom π] [IsCommMonObj B.X]
    {p : ℕ} [Fact p.Prime] [CharP Ω p]

theorem Eval.card (E : Eval (B := B) π)
    (hB : IsBaseChange (algebraMap k Ω) A.X B.X pr)
    (power : IsPowerMap A π₀ p) (e : π.left ≫ pr = pr ≫ π₀.left)
    {m : ℕ} (hm : 0 < m)
    [IsMonHom (E.ev (kernelPoly p m))]
    (ne : B.deg (E.ev (kernelPoly p m)) ≠ 0) :
    Nat.card (onPoints B (E.ev (kernelPoly p m)) (specAlong (algebraMap Ω Ω))).ker =
      B.deg (E.ev (kernelPoly p m)) :=
  degree_points (B := B) (E.ev (kernelPoly p m)) (fun R _ _ _ _ y hy h =>
    letI : CharP R p := charP_of_injective_algebraMap (algebraMap Ω R).injective p
    have fix := fixed_of_geometric (p := p) (m := m)
      (onPoints B π (specAlong (algebraMap Ω R))) y ((E.sum y p m).symm.trans h)
    identity_periodic (p := p) hB power e y (Nat.mul_pos hm (Fact.out : p.Prime).pos)
      fix (origin_of_subgroup y hy)) ne

theorem point_count {P : ℤ[X]} {g ℓ n : ℕ} [Fact ℓ.Prime]
    (ring : St_end_ring) (charpoly : St_charpoly)
    (hB : IsBaseChange (algebraMap k Ω) A.X B.X pr)
    (power : IsPowerMap A π₀ p) (e : π.left ≫ pr = pr ≫ π₀.left)
    (hg : SmoothOfRelativeDimension g B.X.hom) (hP : P.Monic)
    (L : Label g p P) (hπ : IsCharpoly B π P) (hℓ : (ℓ : Ω) ≠ 0)
    (S : Coord ℓ n B.Pt) (M : Matrix (Fin n) (Fin n) ℚ_[ℓ])
    (hM : S.Induces S (· ≫ π) M)
    [Finite {y : B.Pt // y ^ (p^2 : ℕ) = 1}] :
    Nat.card {y : B.Pt // y ^ p = 1} = p ^ L.rank :=
  let ⟨E⟩ := eval_exists (B := B) (π := π) ring
  have t := (hπ ℓ n S M hℓ hM).1
  matrix_count (Ω := AlgebraicClosure ℚ_[ℓ]) L hP M t
    (det_aeval _ _ _ M) (onPoints B π (specAlong (algebraMap Ω Ω)))
    (projected_inj (p := p) hB power e) fun m hm =>
      let α := E.ev (kernelPoly p m)
      letI : IsMonHom α := E.mon _
      let ⟨_,_,_,ha⟩ := charpoly Ω p B g α hg inferInstance
      have deg := (ha ℓ n S _ hℓ (E.induced S M hM (kernelPoly p m))).2
      ⟨onPoints B α _, B.deg α, fun y => E.sum y p m, deg, E.card hB power e hm⟩

end OrdinaryGeometry.Fibre
end
end

/- TorsionFinite -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms
open EndomorphismCharpoly FiniteSubgroupRank Polynomial
open scoped MonObj Classical
noncomputable section
namespace OrdinaryGeometry.Fibre

variable {Ω : Type} [Field Ω] {B : AbelianVariety Ω} {π : B.X ⟶ B.X}

theorem Eval.natAction (E : Eval (B := B) π) {T : Over (Spec (.of Ω))}
    (y : T ⟶ B.X) (n : ℕ) : y ≫ E.ev (n : ℤ[X]) = y ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, E.zero, MonObj.comp_one, pow_zero]
  | succ n ih => rw [Nat.cast_succ, E.add, E.one, MonObj.comp_mul, Category.comp_id, ih, pow_succ]

theorem finite_torsion [IsAlgClosed Ω] {p g ℓ d : ℕ}
    [Fact p.Prime] [CharP Ω p] [Fact ℓ.Prime]
    (E : Eval (B := B) π) (charpoly : St_charpoly)
    (hg : SmoothOfRelativeDimension g B.X.hom) (hℓ : (ℓ : Ω) ≠ 0)
    (S : Coord ℓ d B.Pt) (M : Matrix (Fin d) (Fin d) ℚ_[ℓ])
    (hM : S.Induces S (· ≫ π) M) (n : ℕ) (hn : n ≠ 0) :
    Finite {x : B.Pt // x ^ n = 1} :=
  let α := E.ev (n : ℤ[X])
  letI : IsMonHom α := E.mon _
  let ⟨_,_,_,ha⟩ := charpoly Ω p B g α hg inferInstance
  have t := (ha ℓ d S _ hℓ (E.induced S M hM (n : ℤ[X]))).2
  have ne : B.deg α ≠ 0 :=
    have hn' : (n : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hn
    fun h =>
      have t' : (n : ℚ_[ℓ]) ^ d = 0 := by
        rw [map_natCast, ← nsmul_one, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ],
          Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, h, Nat.cast_zero] at t
        exact t
      pow_ne_zero d hn' t'
  have hf : IsFinite (AbelianVariety.kerStr α) :=
    Classical.byContradiction fun no => ne (by rw [AbelianVariety.deg, ite_eq_right no])
  letI : IsFinite (kerι B α ≫ B.X.hom) := by rwa [kerι_hom]
  letI : IsClosedImmersion (kerι B α) := (isSubgroupScheme B α).1
  let e : {x : B.Pt // ∃ t, t ≫ kerι B α = x.left} ≃ {x : B.Pt // x ^ n = 1} :=
    Equiv.subtypeEquivRight fun x => (mem_ker B α _ x).trans
      (by rw [show α = E.ev (n : ℤ[X]) from rfl, E.natAction])
  letI := FiniteSubgroupRank.finite_points (A := B) (κ := kerι B α)
  Finite.of_equiv _ e

end OrdinaryGeometry.Fibre
end
end

/- PowerValue -/
section
open GaussianFoundations.Motives.Arithmetic Polynomial
noncomputable section
namespace OrdinaryReduction.WeilData

variable {K R : Type} [Field K] [CharZero K]
  [CommRing R] {n g p : ℕ} {P : ℤ[X]}

theorem power_roots (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra R Ω]
    (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (M ^ k).charpoly.aroots Ω = (M.charpoly.aroots Ω).map (· ^ k) :=
  eq_of_power_sums fun j =>
    by
      rw [← trace_pow Ω (M ^ k) j, ← pow_mul, trace_pow Ω M, Multiset.map_map]
      simp only [Function.comp_def, pow_mul]

theorem power_value (M : Matrix (Fin n) (Fin n) K)
    (hM : M.charpoly = P.map (Int.castRingHom K))
    (hm : P.Monic) (L : Label g p P) {h : ℕ} (hh : h ≤ n) (k : ℕ) :
    exteriorValue h (M ^ k) = (L.coefficient h k : K) :=
  let ⟨A,hA⟩ := exists_companion hm
  have hn : n = P.natDegree := by
    have d : M.charpoly.natDegree = n := by simp
    rw [← d, hM, hm.natDegree_map]
  have int : exteriorValue h (A ^ k) = L.coefficient h k :=
    Int.cast_injective (α := ℂ) (by
      change algebraMap ℤ ℂ (exteriorValue h (A ^ k)) = _
      rw [exterior_aroots _ (hh.trans_eq hn), power_roots, hA, label_power])
  let W := AlgebraicClosure K
  have roots : M.charpoly.aroots W = A.charpoly.aroots W :=
    have e : (algebraMap K W).comp (Int.castRingHom K) = algebraMap ℤ W :=
      RingHom.ext fun x => by simp
    by rw [hA, hM, aroots_def, aroots_def, Polynomial.map_map, e]
  (algebraMap K W).injective (by
    rw [map_intCast, ← int]
    change _ = algebraMap ℤ W (exteriorValue h (A ^ k))
    rw [exterior_aroots _ hh,
      exterior_aroots _ (hh.trans_eq hn), power_roots, power_roots, roots])

end OrdinaryReduction.WeilData
end
end

/- ResidueGeometry -/
section
open CategoryTheory AlgebraicGeometry NumberField MainClauses.AbelianCuspForms
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F} {g : ℕ}
    {B : AbelianVariety F}

abbrev res (v : FinitePlace F) := IsLocalRing.ResidueField (ringAt v)

theorem residue_finite (D : Reduction B v g) (hp : (absNorm v).Prime) :
    Finite (res v) :=
  Nat.finite_of_card_ne_zero (D.card.trans_ne hp.ne_zero)

theorem residue_char (D : Reduction B v g) (hp : (absNorm v).Prime) :
    CharP (res v) (absNorm v) :=
  letI : Fact (absNorm v).Prime := ⟨hp⟩
  letI : Fintype (res v) := @Fintype.ofFinite _ (residue_finite D hp)
  charP_of_card_eq_prime (Nat.card_eq_fintype_card.symm.trans D.card)

theorem geometric_char (D : Reduction B v g) (hp : (absNorm v).Prime) :
    CharP (AlgebraicClosure (res v)) (absNorm v) :=
  letI := residue_char D hp
  charP_of_injective_algebraMap (algebraMap (res v) _).injective _

theorem weil_value (hw : St_weil_bound) (D : Reduction B v g) (hp : (absNorm v).Prime)
    {P : Polynomial ℤ} (h : IsCharpoly D.B D.π P) (z : ℂ)
    (hz : Polynomial.aeval z P = 0) : ‖z‖^2 = absNorm v :=
  letI := residue_finite D hp
  have pow : IsPowerMap D.A₀ D.π₀ (Nat.card (res v)) := D.card.symm ▸ D.power
  (hw _ D.A₀ D.B D.pr₁ D.π₀ D.π P D.geometric pow D.lifts.2 h z hz).trans
    (congrArg Nat.cast D.card)

end OrdinaryGeometry.Fibre
end
end

/- LocalFibre -/
section
open CategoryTheory AlgebraicGeometry NumberField MainClauses.AbelianCuspForms
open OrdinaryReduction.WeilData EndomorphismCharpoly
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F} {g : ℕ}
    {B : AbelianVariety F}

theorem point_rank (ct : St_count) (ring : St_end_ring) (cp : St_charpoly)
    (D : Reduction B v g) (away : (101 : 𝓞 F) ∉ v.asIdeal)
    {P : Polynomial ℤ} (hm : P.Monic) (char : IsCharpoly D.B D.π P)
    (L : Label g (absNorm v) P) :
    Nat.card {x : D.B.Pt // x ^ absNorm v = 1} = absNorm v ^ L.rank :=
  let p := absNorm v
  let Ω := AlgebraicClosure (res v)
  letI : Fact p.Prime := ⟨L.hp⟩
  letI : CharP Ω p := geometric_char D L.hp
  letI : IsMonHom D.π := D.lifts.1
  letI : IsCommMonObj D.B.X := isCommMonObj_of_isProper_of_geometricallyIntegral D.B.X
  have nz : ((101 : ℕ) : Ω) ≠ 0 :=
    (D.cast_zero 101).not.mpr (by simpa using away)
  have hc (n : ℕ) :
      Nat.card {y : D.B.Pt // y ^ (101^n : ℕ) = 1} = (101^n : ℕ)^(2*g) :=
    ct Ω Ω (algebraMap Ω Ω) D.B g (101^n) D.smoothB (by rw [Nat.cast_pow]; exact pow_ne_zero _ nz)
  let ⟨S⟩ := coord_exists 101 (2*g) D.B.Pt (GoodReductionLemmas.comm_points D.B _) hc
  let ⟨M,hM,_⟩ := (MainClauses.AbelianCuspForms.lift 101 _ _ _ _ S S
    (onPoints D.B D.π (specAlong (algebraMap Ω Ω)))).1
  let ⟨E⟩ := eval_exists (B := D.B) (π := D.π) ring
  letI : Finite {x : D.B.Pt // x ^ (p^2 : ℕ) = 1} :=
    finite_torsion (p := p) E cp D.smoothB nz S M hM (p^2) (pow_ne_zero _ L.hp.ne_zero)
  point_count (p := p) ring cp D.geometric D.power D.lifts.2 D.smoothB hm L char nz S M hM

end OrdinaryGeometry.Fibre
end
end

/- TraceRealized -/
section
open CategoryTheory AlgebraicGeometry NumberField MainClauses.AbelianCuspForms
open OrdinaryReduction.WeilData Polynomial Filter
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F} {g : ℕ}
    {B : AbelianVariety F}

def away (v : FinitePlace F) : Prop := ((101 : ℕ) : 𝓞 F) ∉ v.asIdeal

theorem away_cofinite : ∀ᶠ v : FinitePlace F in cofinite, away v :=
  have t := Ideal.finite_factors (I := Ideal.span {((101 : ℕ) : 𝓞 F)})
    (by simp)
  have w : {v : FinitePlace F | ((101 : ℕ) : 𝓞 F) ∈ v.asIdeal}.Finite :=
    by simpa only [Ideal.dvd_span_singleton] using t
  w.eventually_cofinite_notMem

structure GeometricLaws : Prop where
  count : St_count
  ring : St_end_ring
  charpoly : St_charpoly
  weil : St_weil_bound
  reduction : St_reduction
  comm : ∀ (R : Type) [CommRing R] (M : AbelianScheme R), IsCommMonObj M.X

theorem frob_char (D : Reduction B v g) (av : away v)
    {P : ℤ[X]} (char : IsCharpoly D.B D.π P)
    (T : Tate 101 B) (σ : AutOver F) (hσ : IsFrobeniusAt v σ) :
    (T.ρ σ).val.charpoly = P.map (Int.castRingHom _) :=
  let ⟨S,hS,_⟩ := (D.tate 101 T σ av).2 hσ
  (char 101 _ S _ ((D.cast_zero 101).not.mpr av) hS).1

theorem label_exists_at (laws : GeometricLaws) (D : Reduction B v g)
    (hp : (absNorm v).Prime) :
    ∃ (P : ℤ[X]) (_ : P.Monic) (_ : IsCharpoly D.B D.π P), Nonempty (Label g (absNorm v) P) :=
  letI : Fact (absNorm v).Prime := ⟨hp⟩
  letI := geometric_char D hp
  let ⟨P,hm,deg,char⟩ := laws.charpoly _ (absNorm v) D.B g D.π D.smoothB D.lifts.1
  ⟨P,hm,char,label_exists hp hm deg (weil_value laws.weil D hp char)⟩

end OrdinaryGeometry.Fibre
end
end

/- LabelSupply -/
section
open CategoryTheory AlgebraicGeometry NumberField MainClauses.AbelianCuspForms
open OrdinaryReduction.WeilData Polynomial Filter
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra K F]
  {g : ℕ} {B : AbelianVariety F} {A : AbelianVariety K}
  {a : B.X.left ⟶ A.X.left}

structure TraceMatch (Z : Labels F g) (T : Tate 101 B) : Prop where
  unramified (v : FinitePlace F) : v ∈ Z.D → ∀ σ, IsInertiaAt v σ → T.ρ σ = 1
  monic (v) : (Z.P v).Monic
  frob (v : kept g Z.D) (σ : AutOver F) : IsFrobeniusAt v.val σ →
    (T.ρ σ).val.charpoly = (Z.P v).map (Int.castRingHom _)

theorem TraceMatch.trace {Z : Labels F g} {T : Tate 101 B} (h : TraceMatch Z T)
    (v : kept g Z.D) (σ : AutOver F) (hσ : IsFrobeniusAt v.val σ)
    (i k : ℕ) (hi : i ≤ T.N) :
    exteriorValue i ((T.ρ σ).val ^ k) = ((Z.L v).coefficient i k : ℚ_[101]) :=
  power_value _ (h.frob v σ hσ) (h.monic v) (Z.L v) hi k

theorem supply_labels (laws : GeometricLaws) (hg : SmoothOfRelativeDimension g B.X.hom)
    (base : IsBaseChange (algebraMap K F) A.X B.X a) :
    ∃ Z : Labels F g, (∀ v, (Z.L v).rank = g → v.val ∈ goodOrdinary (L := F) g A.X) ∧
      ∀ T : Tate 101 B, TraceMatch Z T :=
  let U := {v : FinitePlace F | Nonempty (Reduction B v g) ∧ away v}
  have full : U ∈ cofinite := (laws.reduction F B g hg).and away_cofinite
  let D (v : kept g U) := Classical.choice v.property.1.1
  have lab (v : kept g U) := label_exists_at laws (D v) v.property.2.1
  let P (v : kept g U) := (lab v).choose
  have ok (v : kept g U) := (lab v).choose_spec
  let L (v : kept g U) := Classical.choice (ok v).choose_spec.choose_spec
  let Z : Labels F g := ⟨U,full,P,L⟩
  have ord (v : kept g U) (t : (L v).rank = g) : v.val ∈ goodOrdinary (L := F) g A.X :=
    have av : (101 : 𝓞 F) ∉ v.val.asIdeal := by simpa [away] using v.property.1.2
    have q := point_rank laws.count laws.ring laws.charpoly (D v) av
      (ok v).choose (ok v).choose_spec.choose (L v)
    Models.good_of_reduction base (D v) (laws.comm _ _)
      (geometric_char (D v) v.property.2.1) (q.trans (congrArg (absNorm v.val ^ ·) t))
  ⟨Z, ord, fun T =>
    ⟨fun _ h σ => ((Classical.choice h.1).tate 101 T σ h.2).1,
     fun v => (ok v).choose, fun v σ =>
       frob_char (D v) v.property.1.2 (ok v).choose_spec.choose T σ⟩⟩

end OrdinaryGeometry.Fibre
end
end

/- GaloisBridge -/
section
open NumberField IntermediateField Filter
noncomputable section
namespace OrdinaryGeometry.ConnectedField

variable {F : Type} [Field F]
    (E : IntermediateField F (AlgebraicClosure F))

def chooseIso (J K : Type) [Field J] [Field K] [Algebra J K] [IsAlgClosure J K] :
    AlgebraicClosure J ≃ₐ[J] K := IsAlgClosure.equiv J _ _

def closureIso : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure F :=
  letI : IsAlgClosure E (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  chooseIso E _

def restrict : AutOver E ≃* E.fixingSubgroup :=
  let c := closureIso E
  let j : AutOver E ≃* (AlgebraicClosure F ≃ₐ[E] AlgebraicClosure F) :=
    { toFun := fun σ => (c.symm.trans σ).trans c
      invFun := fun τ => (c.trans τ).trans c.symm
      left_inv := fun σ => AlgEquiv.ext fun x => by simp
      right_inv := fun τ => AlgEquiv.ext fun x => by simp
      map_mul' := fun σ τ => AlgEquiv.ext fun x => by simp }
  j.trans (fixingSubgroupEquiv E).symm

def liftAut : AutOver E →* AutOver F := E.fixingSubgroup.subtype.comp (restrict E).toMonoidHom

theorem lift_apply (σ : AutOver E) (x) :
    liftAut E σ (closureIso E x) = closureIso E (σ x) :=
  by change closureIso E (σ ((closureIso E).symm _)) = _; rw [AlgEquiv.symm_apply_apply]

theorem lift_range : Set.range (liftAut E) = (E.fixingSubgroup : Set (AutOver F)) :=
  Set.ext fun σ => ⟨fun ⟨τ,h⟩ => h ▸ (restrict E τ).property, fun h =>
    let ⟨τ,e⟩ := (restrict E).surjective ⟨σ,h⟩
    ⟨τ, congrArg Subtype.val e⟩⟩

theorem lift_continuous [NumberField F] [NumberField E] : Continuous (liftAut E) :=
  continuous_of_continuousAt_one _ fun s hs => by
    rw [map_one] at hs
    obtain ⟨U, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ s).mp hs
    let _ : NumberField U := NumberField.of_module_finite F U
    let j := (closureIso E).symm.toRingEquiv.toRingHom.comp (algebraMap U (AlgebraicClosure F))
    have op := Weights.Field.isOpen_fixing (F := E) j
    refine mem_map.mpr (mem_of_superset (op.mem_nhds (show (1 : AutOver E) ∈ _ from
      fun _ => rfl)) fun σ h => sub fun x => ?_)
    have t := lift_apply E σ ((closureIso E).symm x)
    have e : σ ((closureIso E).symm x) = (closureIso E).symm x := h x
    rwa [e, AlgEquiv.apply_symm_apply] at t

end OrdinaryGeometry.ConnectedField
end
end

/- GaloisPoints -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms
open OrdinaryGeometry.Models
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.ConnectedField

variable {F : Type} [Field F] (E : IntermediateField F (AlgebraicClosure F))

def overIso :
    geoSource F ≅ Over.mk ((geoSource E).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap F E))) :=
  let c := (closureIso E).toRingEquiv.toRingHom
  have eqWitness : c.comp ((algebraMap E (AlgebraicClosure E)).comp (algebraMap F E)) =
      algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun x => (closureIso E).commutes (algebraMap F E x)
  Over.isoMk (specIso (closureIso E).toRingEquiv)
    (by
      change Spec.map (CommRingCat.ofHom c) ≫
        Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap F E)) =
            Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, eqWitness])

variable {E} {A : AbelianVariety F} {B : AbelianVariety E}
    {pr : B.X.left ⟶ A.X.left} (h : IsBaseChange (algebraMap F E) A.X B.X pr)

def pointMap : B.BarPt ≃* A.BarPt :=
  ((of_baseChange h).points (geoSource E)).trans (precompose (overIso E).symm A.X)

theorem point_left (x : B.BarPt) :
    (pointMap h x).left = Spec.map (CommRingCat.ofHom (closureIso E).toRingEquiv.toRingHom) ≫
      x.left ≫ pr := rfl

theorem point_galois (σ : AutOver E) (x : B.BarPt) :
    pointMap h (onSource σ ≫ x) = onSource (liftAut E σ) ≫ pointMap h x :=
  let c := (closureIso E).toRingEquiv.toRingHom
  have t : c.comp σ.toAlgHom.toRingHom =
      (liftAut E σ).toAlgHom.toRingHom.comp c :=
    RingHom.ext fun x => (lift_apply E σ x).symm
  have w : Spec.map (CommRingCat.ofHom c) ≫ (onSource σ).left =
      (onSource (liftAut E σ)).left ≫ Spec.map (CommRingCat.ofHom c) :=
    by
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) =
        Spec.map (CommRingCat.ofHom (liftAut E σ).toAlgHom.toRingHom) ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, t]
  Over.OverMorphism.ext (by
    rw [point_left, Over.comp_left, Over.comp_left, point_left, Category.assoc,
      ← Category.assoc, w, Category.assoc])

end OrdinaryGeometry.ConnectedField
end
end

/- GaloisTate -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms NumberField
open OrdinaryGeometry.ConnectedField
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Lattice

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] {E : IntermediateField F (AlgebraicClosure F)}
    {A : AbelianVariety F} {B : AbelianVariety E} {g : ℕ}
    {pr : B.X.left ⟶ A.X.left} (h : IsBaseChange (algebraMap F E) A.X B.X pr)
    (D : Data A g)

def Data.moved : Coord 101 (2*g) B.BarPt where
  p := (pointMap h).symm.toMonoidHom.comp D.S.p
  ker x :=
    show (pointMap h).symm (D.S.p (.ofAdd x)) = 1 ↔ _ from
      (pointMap h).symm.map_eq_one_iff.trans (D.S.ker x)
  range y :=
    have eqWitness : y ∈ Set.range ((pointMap h).symm.toMonoidHom.comp D.S.p) ↔
        pointMap h y ∈ Set.range D.S.p :=
      ⟨fun ⟨a,ha⟩ => ⟨a,(pointMap h).symm_apply_eq.mp ha⟩,
       fun ⟨a,ha⟩ => ⟨a,(pointMap h).symm_apply_eq.mpr ha⟩⟩
    eqWitness.trans ((D.S.range _).trans (exists_congr fun m => by rw [← map_pow, (pointMap h).map_eq_one_iff]))

variable [NumberField F] [NumberField E]

def Data.base : Data B g where
  S := D.moved h
  ρ := D.ρ.comp (liftAut E)
  continuous := D.continuous.comp (lift_continuous E)
  gal σ x :=
    have e (x) : pointMap h ((D.moved h).p (.ofAdd x)) = D.S.p (.ofAdd x) :=
      (pointMap h).apply_symm_apply _
    (pointMap h).injective (by rw [e, point_galois, e]; exact D.gal _ _)

theorem Data.matrix_base (σ : AutOver E) :
    (D.base h).matrix σ = D.matrix (liftAut E σ) := rfl

end OrdinaryGeometry.Lattice
end
end

/- BaseContinuation -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms NumberField
open OrdinaryGeometry.ConnectedField
noncomputable section
namespace OrdinaryGeometry.Lattice

variable {F : Type} [Field F] [NumberField F]
    {E : IntermediateField F (AlgebraicClosure F)} [FiniteDimensional F E] [NumberField E]
    {A : AbelianVariety F} {B : AbelianVariety E} {g : ℕ}
    {pr : B.X.left ⟶ A.X.left} (h : IsBaseChange (algebraMap F E) A.X B.X pr)
    (D : Data A g)

theorem lift_open (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [NumberField E] : IsOpenMap (liftAut E) :=
  have inj : Function.Injective (liftAut E) :=
    fun _ _ e => (ConnectedField.restrict E).injective (Subtype.ext e)
  have rg : IsOpen (Set.range (liftAut E)) :=
    (lift_range E).symm ▸ IntermediateField.fixingSubgroup_isOpen E
  let op : Topology.IsOpenEmbedding (liftAut E) :=
    ⟨((lift_continuous E).isClosedEmbedding inj).isEmbedding,rg⟩
  op.isOpenMap

theorem Data.continuation_base (c : TorsionCount A g) (c' : TorsionCount B g)
    (hc : (D.coordinates c).PolynomialContinuation E.fixingSubgroup) :
    ((D.base h).coordinates c').PolynomialContinuation Set.univ :=
  fun U ho σ hs _ P hp τ _ =>
    let W := liftAut E '' U
    have sub (a : AutOver E) : liftAut E a ∈ E.fixingSubgroup :=
      (ConnectedField.restrict E a).property
    have coords (τ : AutOver E) : Orbit.coords (D.coordinates c).geometricMatrix (liftAut E τ) =
        Orbit.coords ((D.base h).coordinates c').geometricMatrix τ :=
      funext fun ⟨s,i,j⟩ => by
        cases s
        · simp only [Orbit.coords, Bool.false_eq_true, ↓reduceIte, ← map_inv]; rfl
        · rfl
    have vanish : ∀ a ∈ W, MvPolynomial.eval
        (Orbit.coords (D.coordinates c).geometricMatrix a) P = 0 :=
      fun _a ⟨b,hb,he⟩ => by rw [← he, coords]; exact hp b hb
    by rw [← coords]; exact hc W (lift_open E U ho) _ ⟨σ,hs,rfl⟩ (sub σ) P vanish _ (sub τ)

end OrdinaryGeometry.Lattice
end
end

/- AnalyticLaw -/
section
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms NumberField
open OrdinaryGeometry.Lattice OrdinaryGeometry.Fibre
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry

/-- After restriction to the one connected field the analytic comparison
uses polynomial continuation on every nonempty open subset. -/
def AnalyticLaw : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
    ∀ (B : AbelianVariety F) (D : Lattice.Data B g) (c : TorsionCount B g),
      (D.coordinates c).PolynomialContinuation Set.univ →
        ∀ Z : Labels F g, TraceMatch Z D.tate → Z.primes.Probes g

theorem geometric_of_laws (geo : GeometricLaws) (analytic : AnalyticLaw) : GeometricSupply :=
  fun K _ _ g hg _A _ ab =>
    let X := asAV ab
    have smooth : SmoothOfRelativeDimension g X.X.hom := ab.2.1
    let ⟨D⟩ := data_available X geo.count smooth
    let c := torsion_of_count geo.count smooth
    ⟨D.coordinates c, D.coordinates_continuous c, fun E _ _ _ hc =>
      let ⟨Y,_pr,base,sm⟩ := base_change.1 K E (algebraMap K E) X.X
      let c' := torsion_of_count geo.count (B := Y) (sm g smooth)
      let ⟨Z,ord,tr⟩ := supply_labels geo (sm g smooth) base
      ⟨Z,ord,analytic E g hg Y (D.base base) c'
        (D.continuation_base base c c' hc) Z (tr _)⟩⟩

theorem connected_of_laws (geo : GeometricLaws) (analytic : AnalyticLaw) : ConnectedDensityOne :=
  connected_of_geometric (geometric_of_laws geo analytic)

theorem potential_of_laws (geo : GeometricLaws) (analytic : AnalyticLaw) : PotentialDensityOne :=
  potential_of_connected (connected_of_laws geo analytic)

end OrdinaryGeometry
end
end

/- GaloisCosets -/
section
open NumberField Filter GaussianFoundations.Motives Weights.Field
open MainClauses.AbelianCuspForms OrdinaryGeometry.Fibre
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable (F : Type) [Field F] [NumberField F]

abbrev subgroup : Subgroup GalQ := (toQ F).range

def toSub : AutOver F ≃* subgroup F :=
  MulEquiv.ofBijective (toQ F).rangeRestrict
    ⟨fun _ _ h => toQ_injective (congrArg Subtype.val h),
     fun y => let ⟨x,h⟩ := y.property; ⟨x,Subtype.ext h⟩⟩

theorem toSub_cont : Continuous (toSub F) :=
  continuous_toQ.subtype_mk _

theorem fromSub_cont : Continuous (toSub F).symm :=
  Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (toSub F).toEquiv)
    (toSub_cont F)

theorem clopen : IsClopen (subgroup F : Set GalQ) :=
  ⟨(continuous_toQ.isClosedEmbedding toQ_injective).isClosed_range, isOpen_range_toQ⟩

variable {F} {g : ℕ} {B : AbelianVariety F}

theorem eventually_under {U : Set (FinitePlace F)} (cof : U ∈ cofinite) :
    ∀ᶠ p : ℕ in atTop, ∀ v : FinitePlace F, below v = p → v ∈ U :=
  let ⟨s,h⟩ := ShtukaTheory.Galois.exists_finset_of_cofinite
    (show ∀ᶠ v in cofinite, v ∈ U from cof)
  (eventually_gt_atTop (s.sup id)).mono fun _ ht v e =>
    h v (fun hv => not_lt_of_ge (show below v ≤ s.sup id from Finset.le_sup (f := id) hv)
      (e.symm ▸ ht))

theorem inertia_ok {Z : Labels F g} {T : Tate 101 B} (h : TraceMatch Z T) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ : GalQ, InInertia p σ →
      ∃ τ : AutOver F, toQ F τ = σ ∧ T.ρ τ = 1 :=
  have op : (subgroup F : Set GalQ) ∈ nhds (1 : GalQ) :=
    (clopen F).2.mem_nhds (subgroup F).one_mem
  ((eventually_under Z.full).and (eventually_inertia_subset op)).mono fun p good hp σ hσ =>
    let ⟨τ,e⟩ := show σ ∈ (toQ F).range from good.2 hp hσ.mem
    have t : InInertia p (toQ F τ) := e.symm ▸ hσ
    let ⟨v,hv,hi⟩ := Weights.Field.of_isInertia_toQ (K := F) (σ := τ) hp t
    ⟨τ,e,h.unramified v (good.1 v hv) τ hi⟩

end OrdinaryGeometry.Cosets
end
end

/- PowerBound -/
section
open Finset Polynomial
noncomputable section
namespace OrdinaryReduction.WeilData

variable {g p h : ℕ} {P : ℤ[X]}

theorem Label.coefficient_pow_bound (L : Label g p P) (h k : ℕ) :
    |(L.coefficient h k : ℝ)| ≤ (p : ℝ) ^ (2*g+k*h) :=
  have hp : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr L.hp.two_le
  have le (i : Fin (2*g)) : ‖L.a i‖ ≤ p :=
    le_of_not_gt fun gt => by nlinarith [L.weight i]
  let I := (univ : Finset (Fin (2*g))).powersetCard h
  have bound (s) (hs : s ∈ I) : ‖∏ i ∈ s, L.a i ^ k‖ ≤ (p : ℝ)^(k*h) :=
    calc
      _ = ∏ i ∈ s, ‖L.a i‖ ^ k := by simp only [norm_prod, norm_pow]
      _ ≤ ∏ _i ∈ s, (p : ℝ)^k := prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) k)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (le i) k)
      _ = _ := by rw [prod_const, (mem_powersetCard.mp hs).2, pow_mul]
  have cnt : (I.card : ℝ) ≤ (p : ℝ)^(2*g) :=
    have sub : I ⊆ (univ : Finset (Fin (2*g))).powerset :=
      fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1
    have hc : I.card ≤ 2 ^ (2*g) :=
      by simpa only [card_powerset, card_univ, Fintype.card_fin] using card_le_card sub
    (Nat.cast_le.mpr hc).trans
      (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_le_pow_left₀ (by norm_num) hp _)
  calc
    _ = ‖(L.coefficient h k : ℂ)‖ := by simp
    _ = ‖∑ s ∈ I, ∏ i ∈ s, L.a i ^ k‖ := by rw [L.formula]
    _ ≤ ∑ _s ∈ I, (p : ℝ)^(k*h) := (norm_sum_le _ _).trans (sum_le_sum bound)
    _ = I.card * (p : ℝ)^(k*h) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right cnt (by positivity)

end OrdinaryReduction.WeilData
end
end

/- TranslatePolynomial -/
section
open MvPolynomial OrdinaryReduction.WeilData OrdinaryGeometry.Orbit
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G A R K : Type} [Group G] [Group A] [CommRing R] [Field K] {n : ℕ}

def realized (x : A → Orbit.Index (Fin n) → K) (e : A → G)
    (ι : R →+* K) : Submodule R (G → R) where
  carrier := {u | ∃ P : MvPolynomial (Orbit.Index (Fin n)) K, ∀ a, eval (x a) P = ι (u (e a))}
  zero_mem' := ⟨0,fun _ => by simp⟩
  add_mem' := fun {u v} ⟨P,hP⟩ ⟨Q,hQ⟩ => ⟨P+Q,fun a => by simp [hP,hQ]⟩
  smul_mem' := fun c _ ⟨P,hP⟩ => ⟨C (ι c)*P,fun a => by simp [hP]⟩

theorem realized_span (M : G →* Matrix (Fin n) (Fin n) R)
    (T : A →* Matrix (Fin n) (Fin n) K)
    (e : A → G) (ι : R →+* K) (he : ∀ a, (M (e a)).map ι = T a) (h : ℕ) :
    lattice (fun a => exteriorValue h (M a)) ≤ realized (coords T) e ι :=
  Submodule.span_le.mpr fun _ ⟨b,hb⟩ =>
    let U : Matrix (Fin n) (Fin n) (MvPolynomial (Orbit.Index (Fin n)) K) :=
      Matrix.of fun i j => X (true,i,j)
    let V := (M b).map ι
    let P := exteriorValue h (U * V.map C)
    have t (a) : eval (coords T a) P = ι (exteriorValue h (M (e a * b))) :=
      let φ := eval (coords T a)
      have lhs : φ.mapMatrix U = T a := Matrix.ext fun i j =>
        show eval (coords T a) (X (true,i,j)) = T a i j from eval_X _
      have rhs : φ.mapMatrix (V.map C) = V :=
        Matrix.ext fun i j => eval_C _
      by
        rw [map_mul, map_exteriorValue, map_exteriorValue]
        exact congrArg (exteriorValue h)
          ((map_mul φ.mapMatrix U (V.map C)).trans
            ((congrArg₂ (· * ·) (lhs.trans (he a).symm) rhs).trans
              (map_mul ι.mapMatrix (M (e a)) (M b)).symm))
    hb ▸ show shift b (fun a => exteriorValue h (M a)) ∈ realized (coords T) e ι from ⟨P,t⟩

theorem continuation_span [TopologicalSpace A] [TopologicalSpace G]
    (M : G →* Matrix (Fin n) (Fin n) R) (T : A →* Matrix (Fin n) (Fin n) K)
    (e : A ≃* G) (ce : Continuous e) (ι : R →+* K) (hi : Function.Injective ι)
    (he : ∀ a, (M (e a)).map ι = T a)
    (hc : ∀ U : Set A, IsOpen U → ∀ a ∈ U, ∀ P : MvPolynomial (Orbit.Index (Fin n)) K,
      (∀ y ∈ U, eval (coords T y) P = 0) → ∀ y, eval (coords T y) P = 0)
    (h : ℕ) {u : G → R} (hu : u ∈ lattice (fun a => exteriorValue h (M a)))
    {U : Set G} (op : IsOpen U) (ne : U.Nonempty) (hz : ∀ x ∈ U, u x = 0) : u = 0 :=
  let ⟨P,hP⟩ := realized_span M T e ι he h hu
  let ⟨x,hx⟩ := ne
  have t := hc (e ⁻¹' U) (op.preimage ce) (e.symm x) (by simpa using hx) P
    (fun y hy => (hP y).trans ((congrArg ι (hz (e y) hy)).trans (map_zero ι)))
  funext fun y => hi (by simpa only [hP, e.apply_symm_apply, Pi.zero_apply, map_zero] using t (e.symm y))

end OrdinaryGeometry.Translates
end
end

/- Vanishing -/
section
open MeasureTheory MeasureTheory.Measure Filter Matrix
open scoped Topology Pointwise
noncomputable section
namespace OrdinaryGeometry.Vanishing

variable {G R ι : Type} [Group G] [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : G →* Matrix ι ι R) (v : ι → R)

def annihilator (C : Set G) : Submodule R (ι → R) where
  carrier := {u | ∀ x ∈ C, u ⬝ᵥ (M x *ᵥ v) = 0}
  zero_mem' := fun _ _ => zero_dotProduct _
  add_mem' := fun {u w} hu hw x hx => by rw [add_dotProduct, hu x hx, hw x hx, add_zero]
  smul_mem' := fun c _ hu x hx => by rw [smul_dotProduct, hu x hx, smul_zero]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasure μ]
  [InnerRegularCompactLTTop μ] [IsMulLeftInvariant μ]

theorem overlap {C : Set G} (hc : IsClosed C) (h : μ C ≠ 0) :
    ∀ᶠ g : G in 𝓝 1, μ ((g • C) ∩ C) ≠ 0 :=
  (eventually_nhds_one_measure_smul_sdiff_lt hc.isCompact hc h).mono fun g hg he =>
    have t := measure_inter_add_sdiff (μ := μ) (g • C) hc.measurableSet
    hg.ne (by simpa only [he, zero_add, measure_smul] using t)

theorem open_zero [IsNoetherianRing R] (u : ι → R)
    {S : Set G} (closed : IsClosed S) (pos : μ S ≠ 0) (zero : u ∈ annihilator M v S) :
    ∃ x ∈ S, ∀ᶠ a in 𝓝 x, u ⬝ᵥ (M a *ᵥ v) = 0 :=
  let D := {C : Set G | C ⊆ S ∧ IsClosed C ∧ μ C ≠ 0}
  have ne : D.Nonempty := ⟨S,Set.Subset.rfl,closed,pos⟩
  let C := Function.argmaxOn (annihilator M v) D ne
  have hc : C ∈ D := Function.argmaxOn_mem _ _ _
  have small (E : Set G) (e : E ⊆ C) (k : IsClosed E) (p : μ E ≠ 0) :
      annihilator M v E ≤ annihilator M v C :=
    have sub : annihilator M v C ≤ annihilator M v E := fun _ h x hx => h x (e hx)
    have mem : E ∈ D := ⟨e.trans hc.1,k,p⟩
    Classical.byContradiction fun ht =>
      Function.not_argmaxOn_lt (annihilator M v) D mem (lt_of_le_not_ge sub ht)
  let ⟨x,hx⟩ := nonempty_of_measure_ne_zero hc.2.2
  have t : ∀ᶠ g : G in 𝓝 1, u ⬝ᵥ (M (g⁻¹*x) *ᵥ v) = 0 :=
    (overlap hc.2.1 hc.2.2).mono fun g hg =>
      have mem : u ᵥ* M g⁻¹ ∈ annihilator M v ((g • C) ∩ C) :=
        fun y hy =>
          let ⟨z,hz,eqWitness⟩ := hy.1
          have e : g⁻¹*y = z := (congrArg (g⁻¹ * ·) eqWitness.symm).trans (inv_mul_cancel_left g z)
          by rw [← dotProduct_mulVec, mulVec_mulVec, ← map_mul, e]; exact zero z (hc.1 hz)
      have good := small _ Set.inter_subset_right ((hc.2.1.smul g).inter hc.2.1) hg mem
      by rw [map_mul, ← mulVec_mulVec, dotProduct_mulVec]; exact good x hx
  have f : Tendsto (fun a : G => x*a⁻¹) (𝓝 x) (𝓝 1) :=
    by
      have q := (show Continuous (fun a : G => x*a⁻¹) from continuous_const.mul continuous_inv).tendsto x
      rw [mul_inv_cancel] at q
      exact q
  ⟨x,hc.1 hx,(f.eventually t).mono fun a ha =>
    by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using ha⟩

end OrdinaryGeometry.Vanishing
end
end

/- BlockNull -/
section
open MeasureTheory MeasureTheory.Measure Module Matrix Filter
open scoped Topology
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] {H : Subgroup G} {f : H → R}

def uniqueOpen (f : H → R) : Prop :=
  ∀ z ∈ lattice f, ∀ U : Set H, IsOpen U → U.Nonempty → (∀ x ∈ U, z x = 0) → z = 0

theorem zero_on_block (hu : uniqueOpen f) (z : lattice (extend H f)) (r : G)
    {x : G} (hx : x*r ∈ H) (zero : ∀ᶠ a in 𝓝 x, z.val a = 0) : read H r z.val = 0 :=
  let e (w : H) := w.val * r⁻¹
  let w : H := ⟨x*r,hx⟩
  have t : Tendsto e (𝓝 w) (𝓝 x) :=
    have a : e w = x := mul_inv_cancel_right _ _
    a ▸ (continuous_subtype_val.mul continuous_const : Continuous e).tendsto w
  let ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (t.eventually zero)
  hu _ (read_mem r z.property) U op ⟨w,mem⟩ (fun _ hw => sub hw)

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

theorem block_null [Fintype ι] [DecidableEq ι] (μ : Measure G)
    [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ] [IsMulLeftInvariant μ]
    (closed : IsClosed (H : Set G)) (cont : Continuous (extend H f))
    (hu : uniqueOpen f) (b : Basis ι R (lattice (extend H f))) (z : lattice (extend H f))
    (r : G) (ne : read H r z.val ≠ 0) :
    μ {x | x*r ∈ H ∧ z.val x = 0} = 0 :=
  let S := {x | x*r ∈ H ∧ z.val x = 0}
  have cl : IsClosed S := (closed.preimage (continuous_mul_const r)).inter
    (isClosed_eq (continuous_lattice cont z) continuous_const)
  have e (x : G) : row b 1 ⬝ᵥ (action b x *ᵥ b.equivFun z) = z.val x :=
    by rw [act_repr, evaluate]; exact congrArg z.val (one_mul x)
  have zero : row b 1 ∈ Vanishing.annihilator (action b) (b.equivFun z) S :=
    fun x hx => (e x).trans hx.2
  Classical.byContradiction fun pos =>
    let ⟨x,hx,t⟩ := Vanishing.open_zero _ _ _ cl (μ := μ) pos zero
    ne (zero_on_block hu z r hx.1 (t.mono fun y hy => (e y).symm.trans hy))

end OrdinaryGeometry.Translates
end
end

/- CosetFrobenius -/
section
open NumberField Filter GaussianFoundations.Motives Weights.Field Module
open MainClauses.AbelianCuspForms OrdinaryGeometry.Fibre OrdinaryGeometry.Translates
open OrdinaryReduction.WeilData
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
variable (D : Lattice.Data B g)

def representation : subgroup F →* Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[101] :=
  D.matrix.comp (toSub F).symm.toMonoidHom

theorem on_sub (τ : AutOver F) : representation D (toSub F τ) = D.matrix τ :=
  congrArg D.matrix ((toSub F).symm_apply_apply τ)

theorem representation_cont (i j : Fin (2*g)) :
    Continuous fun w => representation D w i j :=
  have t : Continuous fun τ => (D.ρ τ).val := Units.continuous_val.comp D.continuous
  ((t.matrix_elem i j).subtype_mk (fun τ => D.bounded τ i j)).comp (fromSub_cont F)

theorem representation_one {τ : AutOver F} (hτ : D.tate.ρ τ = 1) :
    representation D (toSub F τ) = 1 :=
  have e : (D.ρ τ).val = (1 : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[101]) :=
    congrArg Units.val hτ
  let ι := algebraMap ℤ_[101] ℚ_[101]
  have z : ι.mapMatrix (D.matrix τ) = ι.mapMatrix 1 :=
    (D.matrix_cast τ).trans (e.trans (map_one _).symm)
  (on_sub D τ).trans (Matrix.ext fun i j =>
    Subtype.ext (congrArg (fun M => M i j) z))

variable (h : ℕ)
abbrev kernelFunction := character (representation D) h

theorem kernel_cont : Continuous (kernelFunction D h) :=
  character_continuous _ _ (clopen F) (representation_cont D)

theorem basis_exists :
    ∃ r : ℕ, Nonempty (Basis (Fin r) ℤ_[101] (lattice (kernelFunction D h))) :=
  letI : Finite (GalQ ⧸ subgroup F) := Subgroup.quotient_finite_of_isOpen _ (clopen F).2
  letI : Fintype (GalQ ⧸ subgroup F) := Fintype.ofFinite _
  let ⟨_n,⟨b⟩⟩ := finite_basis (finite_exterior (representation D) h)
  ⟨_,⟨(blockBasis b).reindex (Fintype.equivFin _)⟩⟩

variable {D h} {r : ℕ} (b : Basis (Fin r) ℤ_[101] (lattice (kernelFunction D h)))

def continuousAction : GalQ →ₜ* Matrix (Fin r) (Fin r) ℤ_[101] :=
  ⟨action b, continuous_action b (kernel_cont D h)⟩

theorem unramified {Z : Labels F g} (tr : TraceMatch Z D.tate) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ ∈ inertia p, continuousAction b σ = 1 :=
  (inertia_ok tr).mono fun p hp prime _ hu =>
    map_inertia (continuousAction b) (fun u hi =>
      action_kernel (representation D) h b u fun a =>
        have t : InInertia p (a⁻¹*u*a) := by simpa only [inv_inv] using hi.conj a⁻¹
        let ⟨τ,e,rτ⟩ := hp prime _ t
        ⟨toSub F τ,e,representation_one D rτ⟩) hu

variable {Z : Labels F g}

theorem realized_unique (D : Lattice.Data B g) (c : Lattice.TorsionCount B g)
    (hc : (D.coordinates c).PolynomialContinuation Set.univ) (h : ℕ)
    (u : subgroup F → ℤ_[101]) (hu : u ∈ lattice (fun a => exteriorValue h (representation D a)))
    (U : Set (subgroup F)) (op : IsOpen U) (ne : U.Nonempty) (hz : ∀ x ∈ U, u x = 0) : u = 0 :=
  let ι := (algebraMap ℚ_[101] GeoScalar).comp (algebraMap ℤ_[101] ℚ_[101])
  have hi : Function.Injective ι :=
    fun _ _ e => Subtype.ext ((algebraMap ℚ_[101] GeoScalar).injective e)
  have he (τ : AutOver F) :
      (representation D (toSub F τ)).map ι = (D.coordinates c).geometricMatrix τ :=
    by rw [on_sub]; rfl
  continuation_span _ _ _ (toSub_cont F) ι hi he
    (fun V v τ ht P hm a => hc V v τ ht (Set.mem_univ _) P hm a (Set.mem_univ _))
    h hu op ne hz

theorem power_at (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (v : kept g Z.D) (τ : AutOver F) (ht : IsFrobeniusAt v.val τ) (k : ℕ) :
    kernelFunction D h (toQ F τ ^ k) = ((Z.L v).coefficient h k : ℤ_[101]) :=
  let ι := algebraMap ℤ_[101] ℚ_[101]
  have hi : Function.Injective ι := fun _ _ e => Subtype.ext e
  have t : kernelFunction D h (toQ F τ ^ k) =
      exteriorValue h (representation D (toSub F τ ^ k)) :=
    character_on _ _ (toSub F τ ^ k)
  hi (by
    rw [t, map_pow, on_sub, map_exteriorValue, map_intCast]
    change exteriorValue h (ι.mapMatrix (D.matrix τ ^ k)) = _
    rw [map_pow]
    exact tr.trace v τ ht h k hh)

theorem eventually_kept (Z : Labels F g) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v : FinitePlace F, absNorm v = p → v ∈ kept g Z.D :=
  ((eventually_under Z.full).and (eventually_gt_atTop (2*g))).mono fun _ e prime v hv =>
    ⟨e.1 v (below_eq_of_placeNorm_eq prime hv),hv.symm ▸ prime,hv.symm ▸ e.2⟩

theorem small_at (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ →
      ∃ z : ℤ, kernelFunction D h σ = z ∧ |(z : ℝ)| ≤ (p : ℝ)^(2*g+h) :=
  (eventually_kept Z).mono fun p good prime σ hσ =>
    if hmem : σ ∈ (toQ F).range then
      let ⟨τ,eqWitness⟩ := hmem
      let ⟨v,e,hv⟩ := of_isFrobenius_toQ (K := F) (σ := τ) prime (eqWitness.symm ▸ hσ)
      have norm : absNorm v = p := e
      let w : kept g Z.D := ⟨v,good prime v norm⟩
      ⟨(Z.L w).coefficient h 1, by simpa only [pow_one, eqWitness] using power_at tr hh w τ hv 1,
        by simpa only [show absNorm w.val = p from norm] using (Z.L w).coefficient_bound h⟩
    else
      ⟨0,(character_off _ _ _ hmem).trans (Int.cast_zero.symm),by simp⟩

end OrdinaryGeometry.Cosets
end
end

/- UniformSmall -/
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace OrdinaryGeometry.Vanishing

variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι]

theorem continuous_reduction (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) :=
  have pos := (Fact.out : Nat.Prime p).pos
  continuous_of_continuousAt_zero _ (by
    rw [ContinuousAt, nhds_discrete (ZMod _), tendsto_pure, map_zero]
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p])
      (zpow_pos (Nat.cast_pos.mpr pos : 0 < (p : ℝ)) (-(n : ℤ)))] with x hx
    rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow,
        ← PadicInt.norm_le_pow_iff_mem_span_pow, ← mem_closedBall_zero_iff])

def small (S : Set X) (W : X → ι → ℤ_[p]) (v : ι → ℤ_[p]) (n : ℕ) : Set X :=
  {x | x ∈ S ∧ PadicInt.toZModPow n (W x ⬝ᵥ v) = 0}

theorem small_anti (S : Set X) (W : X → ι → ℤ_[p]) (v : ι → ℤ_[p]) :
    Antitone (small S W v) :=
  fun i j h x hx => ⟨hx.1,by
    rw [← PadicInt.zmod_cast_comp_toZModPow _ _ h, RingHom.comp_apply, hx.2, map_zero]⟩

theorem small_limit (S : Set X) (W : X → ι → ℤ_[p]) (v : ι → ℤ_[p]) :
    (⋂ n, small S W v n) = {x | x ∈ S ∧ W x ⬝ᵥ v = 0} :=
  Set.ext fun x => Iff.trans Set.mem_iInter
    ⟨fun h => ⟨(h 0).1,PadicInt.ext_of_toZModPow.mp fun n =>
      (h n).2.trans (map_zero _).symm⟩,
     fun h n => ⟨h.1,by rw [h.2, map_zero]⟩⟩

theorem near_small (S : Set X) (W : X → ι → ℤ_[p]) (v : ι → ℤ_[p]) (n : ℕ) :
    ∀ᶠ u in 𝓝 v, small S W u n = small S W v n :=
  let q := PadicInt.toZModPow (p := p) n
  have t : Continuous fun u : ι → ℤ_[p] => q ∘ u :=
    continuous_pi fun i => (continuous_reduction n).comp (continuous_apply i)
  have e : ∀ᶠ u in 𝓝 v, q ∘ u = q ∘ v :=
    (t.tendsto v).eventually (p := fun y => y = q ∘ v) (by rw [nhds_discrete]; exact eventually_pure.mpr rfl)
  e.mono fun u eu => Set.ext fun x =>
    have h : q (W x ⬝ᵥ u) = q (W x ⬝ᵥ v) := by
      rw [RingHom.map_dotProduct, RingHom.map_dotProduct, eu]
    and_congr_right fun _ => iff_of_eq (congrArg (· = 0) h)

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

theorem small_tendsto {S : Set X} (hs : MeasurableSet S) {W : X → ι → ℤ_[p]}
    (cw : Continuous W) (v : ι → ℤ_[p]) (hz : μ {x | x ∈ S ∧ W x ⬝ᵥ v = 0} = 0) :
    Tendsto (μ ∘ small S W v) atTop (𝓝 0) :=
  have ct : Continuous fun x => W x ⬝ᵥ v := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp cw).mul continuous_const
  have meas (n) : MeasurableSet (small S W v n) :=
    hs.inter (isClosed_eq ((continuous_reduction n).comp ct) continuous_const).measurableSet
  have q := tendsto_measure_iInter_atTop
    (s := small S W v) (μ := μ) (fun n => (meas n).nullMeasurableSet) (small_anti S W v)
    ⟨0,measure_ne_top _ _⟩
  by simpa only [small_limit, hz] using q

theorem uniform_small {S : Set X} (hs : MeasurableSet S) {W : X → ι → ℤ_[p]}
    (cw : Continuous W) {C : Set (ι → ℤ_[p])} (hc : IsCompact C)
    (hz : ∀ v ∈ C, μ {x | x ∈ S ∧ W x ⬝ᵥ v = 0} = 0) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v ∈ C, μ (small S W v n) < ε :=
  let U (n : ℕ) := {v | μ (small S W v n) < ε}
  have op (n) : IsOpen (U n) := isOpen_iff_mem_nhds.mpr fun v hv =>
    (near_small S W v n).mono fun u hu => show μ (small S W u n) < ε from hu.symm ▸ hv
  have cover : C ⊆ ⋃ n, U n := fun v hv =>
    let ⟨n,h⟩ := ((small_tendsto μ hs cw v (hz v hv)).eventually_lt_const he).exists
    Set.mem_iUnion.mpr ⟨n,h⟩
  let ⟨t,sub⟩ := hc.elim_finite_subcover U op cover
  (eventually_ge_atTop (t.sup id)).mono fun _ hn v hv =>
    let ⟨_i,hi,hu⟩ := Set.mem_iUnion₂.mp (sub hv)
    (measure_mono (small_anti S W v ((Finset.le_sup (f := id) hi).trans hn))).trans_lt hu

end OrdinaryGeometry.Vanishing
end
end

/- Observations -/
section
open NumberField Filter GaussianFoundations.Motives Weights.Field Module
open MainClauses.AbelianCuspForms OrdinaryGeometry.Fibre OrdinaryGeometry.Translates
open OrdinaryReduction.WeilData
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
variable {D : Lattice.Data B g} {Z : Labels F g} {h k p : ℕ}

def mask (D : Lattice.Data B g) (h k : ℕ) (C : Set ℤ) : Set GalQ :=
  {σ | σ ∈ subgroup F ∧ ∃ a ∈ C, kernelFunction D h (σ^k) = a}

def selected (Z : Labels F g) (p h k : ℕ) (C : Set ℤ) : Set (kept g Z.D) :=
  {v | absNorm v.val = p ∧ (Z.L v).coefficient h k ∈ C}

theorem mask_measurable (D : Lattice.Data B g) (h k : ℕ) (C : Set ℤ) :
    MeasurableSet (mask D h k C) :=
  have eqWitness : mask D h k C = (subgroup F : Set GalQ) ∩
      ⋃ a ∈ C, {σ | kernelFunction D h (σ^k) = a} :=
    Set.ext fun σ => by simp [mask]
  eqWitness.symm ▸ ((clopen F).1.measurableSet.inter
    (MeasurableSet.biUnion C.to_countable fun _ _ =>
      (isClosed_eq ((kernel_cont D h).comp (continuous_pow k)) continuous_const).measurableSet))

theorem fixed_iff (σ : GalQ) (c : Weights.Field.Cosets F) :
    σ • c = c ↔ c.out⁻¹ * (σ * c.out) ∈ subgroup F := by
  rw [← QuotientGroup.eq, ← smul_eq_mul, MulAction.Quotient.mk_smul_out, QuotientGroup.out_eq']
  exact eq_comm

theorem mask_at (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (v : kept g Z.D) (τ : AutOver F) (ht : IsFrobeniusAt v.val τ) (k : ℕ) (C : Set ℤ) :
    toQ F τ ∈ mask D h k C ↔ (Z.L v).coefficient h k ∈ C :=
  have t := power_at tr hh v τ ht k
  ⟨fun ⟨_,a,ha,eqWitness⟩ => (show (Z.L v).coefficient h k = a from
    Int.cast_injective (t.symm.trans eqWitness)).symm ▸ ha,
   fun hc => ⟨⟨τ,rfl⟩,_,hc,t⟩⟩

theorem count_cosets (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr F)
    (good : ∀ v : FinitePlace F, absNorm v = p → v ∈ kept g Z.D)
    {σ : GalQ} (hσ : IsFrobenius p σ) (k : ℕ) (C : Set ℤ) :
    {c : Weights.Field.Cosets F | c.out⁻¹ * (σ * c.out) ∈ mask D h k C}.ncard =
      (selected Z p h k C).ncard :=
  let ⟨pl,bij,frob⟩ := Weights.Field.exists_bijOn (K := F) hp hd hσ
  let S := selected Z p h k C
  have sub : Subtype.val '' S ⊆ {v | Weights.Statement.ResidueFieldSize v = p} :=
    fun _ ⟨_,hv,e⟩ => e ▸ hv.1
  have criterion (c : Weights.Field.Cosets F) (hf : σ • c = c) :
      c.out⁻¹ * (σ * c.out) ∈ mask D h k C ↔ pl c ∈ Subtype.val '' S :=
    let ⟨τ,t⟩ := (fixed_iff σ c).mp hf
    have e : c.out * toQ F τ = σ * c.out := by rw [t, mul_inv_cancel_left]
    have norm : absNorm (pl c) = p := bij.mapsTo hf
    let v : kept g Z.D := ⟨pl c, good _ norm⟩
    have a : (Z.L v).coefficient h k ∈ C ↔ pl c ∈ Subtype.val '' S :=
      ⟨fun ha => ⟨v,⟨norm,ha⟩,rfl⟩,fun ⟨w,hw,eqWitness⟩ =>
        (show v = w from Subtype.ext eqWitness.symm).symm ▸ hw.2⟩
    t ▸ (mask_at tr hh v τ (frob c τ e) k C).trans a
  have eqWitness : {c : Weights.Field.Cosets F | c.out⁻¹ * (σ * c.out) ∈ mask D h k C} =
      {c | σ • c = c} ∩ pl ⁻¹' (Subtype.val '' S) :=
    Set.ext fun c =>
      ⟨fun hx =>
        have hf := (fixed_iff σ c).mpr hx.1
        ⟨hf,(criterion c hf).mp hx⟩,fun hx => (criterion c hx.1).mpr hx.2⟩
  (congrArg Set.ncard eqWitness).trans ((bij.subset_right sub).ncard_eq.trans
    (Set.ncard_image_of_injective S Subtype.val_injective))

end OrdinaryGeometry.Cosets
end
end

/- InertialMasks -/
section
open NumberField Filter GaussianFoundations.Motives Weights.Field Module Matrix
open MainClauses.AbelianCuspForms OrdinaryGeometry.Fibre OrdinaryGeometry.Translates
open OrdinaryReduction.WeilData
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
variable {D : Lattice.Data B g} {Z : Labels F g} {h k p : ℕ}

theorem count_degree (F : Type) [Field F] [NumberField F] :
    Nat.card (Weights.Field.Cosets F) = finrank ℚ F :=
  let e := (Weights.Field.embed F).toRatAlgHom
  have t : subgroup F = e.fieldRange.fixingSubgroup :=
    Subgroup.ext fun σ => mem_range_toQ.trans
      ((show
        (∀ x, σ (Weights.Field.embed F x) = Weights.Field.embed F x) ↔
          (∀ x ∈ e.fieldRange, σ x = x) from
          ⟨fun h _ ⟨x,hx⟩ => hx ▸ h x,fun h x => h _ ⟨x,rfl⟩⟩).trans (e.fieldRange.mem_fixingSubgroup_iff σ).symm)
  have a : finrank ℚ F = (subgroup F).index :=
    e.equivFieldRange.toLinearEquiv.finrank_eq.trans
      ((e.fieldRange.finrank_eq_fixingSubgroup_index).trans (congrArg Subgroup.index t.symm))
  a.symm

def Inertial (p : ℕ) (A : Set GalQ) : Prop :=
  ∀ σ τ : GalQ, σ⁻¹*τ ∈ inertia p → (τ ∈ A ↔ σ ∈ A)

theorem Inertial.conjugate {A : Set GalQ} (h : Inertial p A) (u : GalQ) :
    Inertial p {σ | u⁻¹ * (σ * u) ∈ A} :=
  fun σ τ ht =>
    have t : (u⁻¹*(σ*u))⁻¹*(u⁻¹*(τ*u)) ∈ inertia p :=
      have e : (u⁻¹*(σ*u))⁻¹*(u⁻¹*(τ*u)) = u⁻¹*(σ⁻¹*τ)*(u⁻¹)⁻¹ := by group
      e.symm ▸ (inertia_normal p).conj_mem _ ht _
    h _ _ t

theorem mask_inertial (tr : TraceMatch Z D.tate) (h : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k C, Inertial p (mask D h k C) :=
  let ⟨_r,⟨b⟩⟩ := basis_exists D h
  have t : ∀ᶠ p : ℕ in atTop, p.Prime → (inertia p : Set GalQ) ⊆ subgroup F :=
    eventually_inertia_subset ((clopen F).2.mem_nhds (subgroup F).one_mem)
  ((unramified b tr).and t).mono fun _ e prime k C σ τ hi =>
    have a : τ ∈ subgroup F ↔ σ ∈ subgroup F :=
      by simpa only [mul_inv_cancel_left] using
        (subgroup F).mul_mem_cancel_right (y := σ) (e.2 prime hi)
    have m : action b τ = action b σ :=
      have o : action b (σ⁻¹*τ) = 1 := e.1 prime _ hi
      calc
        _ = action b (σ*(σ⁻¹*τ)) := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, o, mul_one]
    have w (x) : (row b 1 ᵥ* action b (x^k)) ⬝ᵥ column b = kernelFunction D h (x^k) :=
      (column_value b 1 _).trans (congrArg _ (one_mul _))
    have obs : kernelFunction D h (τ^k) = kernelFunction D h (σ^k) :=
      by rw [← w τ, ← w σ, map_pow, map_pow, m]
    and_congr a (by rw [obs])

theorem eventually_count (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobMod p σ → ∀ k C,
      {c : Weights.Field.Cosets F | c.out⁻¹ * (σ * c.out) ∈ mask D h k C}.ncard =
      (selected Z p h k C).ncard :=
  ((mask_inertial tr h).and ((eventually_kept Z).and
    (eventually_gt_atTop (NumberField.discr F).natAbs))).mono fun p good hp σ hσ k C =>
      let ⟨τ,ht,hi⟩ := hσ
      have hd : ¬ (p : ℤ) ∣ NumberField.discr F := fun d =>
        not_le_of_gt good.2.2 (by simpa using Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero F))
      have e : {c : Weights.Field.Cosets F | c.out⁻¹ * (σ * c.out) ∈ mask D h k C} =
          {c : Weights.Field.Cosets F | c.out⁻¹ * (τ * c.out) ∈ mask D h k C} :=
        Set.ext fun c => (good.1 hp k C).conjugate c.out τ σ hi
      (congrArg Set.ncard e).trans (count_cosets tr hh hp hd (good.2.1 hp) ht k C)

end OrdinaryGeometry.Cosets
end
end

/- GaussianCoefficients -/
section
open NumberField Filter GaussianFoundations.Motives Weights.Field Module Matrix
open GaussianFoundations GaussianFoundations.SlidingFunctions
open MainClauses.AbelianCuspForms OrdinaryGeometry.Fibre OrdinaryGeometry.Translates
open MeasureTheory
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
variable {D : Lattice.Data B g} {Z : Labels F g} {h r : ℕ}
    (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin r) ℤ_[101] (lattice (kernelFunction D h)))

def system (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin r) ℤ_[101] (lattice (kernelFunction D h))) : Coefs 101 where
  s := r
  act := continuousAction b
  unramified := unramified b tr
  f := column b
  span_f := span_column b
  t := 0
  type _ := row b 1
  independent := single_type (representation D) h b hh
  faithful := Translates.faithful b

theorem form_value (σ : GalQ) (i : (system tr hh b).TypeIndex) :
    (system tr hh b).form i σ ⬝ᵥ (system tr hh b).f = kernelFunction D h σ :=
  (column_value b 1 σ).trans (congrArg _ (one_mul σ))

theorem small_of_int {ℓ : ℕ} [Fact ℓ.Prime] (M : Coefs ℓ) {σ : GalQ} {c : ℝ} {a : ℤ}
    (read : ∀ i, M.form i σ ⬝ᵥ M.f = a) (bound : |(a : ℝ)| ≤ c) :
    M.Small M.f σ c :=
  fun i =>
    have ex : ∃ z : ℤ, M.form i σ ⬝ᵥ M.f = z := ⟨a, read i⟩
    have e : M.int M.f i σ = a :=
      by rw [Coefs.int, dite_eq_left ex]; exact Int.cast_injective (ex.choose_spec.symm.trans (read i))
    by rw [e]; exact ⟨read i, bound⟩

theorem eventually_small :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobMod p σ →
      (system tr hh b).Small (system tr hh b).f σ ((p : ℝ)^(2*g+h)) :=
  ((unramified b tr).and (small_at tr hh)).mono fun _ e prime σ hσ =>
    let ⟨τ,ht,hi⟩ := hσ
    have eqWitness : (system tr hh b).act σ = (system tr hh b).act τ :=
      have u : (system tr hh b).act (τ⁻¹*σ) = 1 := e.1 prime _ hi
      calc
        _ = (system tr hh b).act (τ*(τ⁻¹*σ)) := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, u, mul_one]
    let ⟨a,t,bd⟩ := e.2 prime τ ht
    small_of_int _ (a := a) (fun i =>
      have q := (form_value tr hh b τ i).trans t
      by unfold Coefs.form at q ⊢; rw [eqWitness]; exact q) bd

open GaussianFoundations.Flag GaussianFoundations.Integers

theorem mostly_integral {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y) :
    T.MostlyIntegral (system tr hh b) :=
  have t : Tendsto (fun p : Nat.Primes => (p : ℕ)) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
  ⟨2*g+h,most_iff.mpr ((likely_of_ae
    ((t.eventually (eventually_small tr hh b)).mono fun p good =>
      (T.isFrobenius p).mono fun _ hv => good p.property _ hv)).filter_mono most_le_likely)⟩

end OrdinaryGeometry.Cosets
end
end

/- ConjugateLaw -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)

theorem real_trivial (γ : Y →ₜ* GalQ) (t : ℝ) : γ (Y.real t) = 1 :=
  by simp

def event (p : Nat.Primes) (A : Set GalQ) : Set L.Place :=
  {v | T.galois (T.θ (p,v)) ∈ A}

theorem measurable_event (p : Nat.Primes) {A : Set GalQ} (meas : MeasurableSet A) :
    MeasurableSet (event T p A) :=
  meas.preimage (T.galois.continuous.measurable.comp
    (T.measurable_θ.comp (measurable_const.prodMk measurable_id)))

theorem law (p : Nat.Primes) {A : Set GalQ} (meas : MeasurableSet A) (hi : Inertial p A) :
    placesOver P p (event T p A) =
      volume {g ∈ unitBand Y 0 | T.galois (g * T.cls p * g⁻¹) ∈ A} :=
  T.law p (meas.preimage T.galois.continuous.measurable)
    (fun z hz u hu => (hi _ _
      (show (T.galois z)⁻¹*T.galois (z*u) ∈ inertia p from
        by rw [map_mul, inv_mul_cancel_left]; exact T.galois_inertia p u hu)).mpr hz)

theorem conjugate_law (p : Nat.Primes) {A : Set GalQ}
    (meas : MeasurableSet A) (hi : Inertial p A) (u : GalQ) :
    placesOver P p (event T p {σ | u⁻¹*(σ*u) ∈ A}) =
      placesOver P p (event T p A) :=
  let ⟨z,e⟩ := T.surjective u
  have t : T.galois (Y.phase z) = u := by simp [Y.phase_apply, e]
  have m : MeasurableSet {σ : GalQ | u⁻¹*(σ*u) ∈ A} :=
    meas.preimage ((continuous_mul_const u).const_mul u⁻¹).measurable
  by
    rw [law T p m (hi.conjugate u), law T p meas hi, ← measure_preimage_mul _ (Y.phase z)]
    simp [unitBand, Y.pos_mul, t, mul_assoc]

end OrdinaryGeometry.Cosets
end
end

/- AverageCount -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

theorem indicator_count {X I : Type} [Fintype I] (U : I → Set X) (x : X) :
    (∑ i, (U i).indicator (1 : X → ℝ) x) = ({i | x ∈ U i}.ncard : ℝ) :=
  have t : {i | x ∈ U i}.toFinset = Finset.univ.filter (fun i => x ∈ U i) :=
    Finset.ext fun i => by simp
  by rw [Set.ncard_eq_toFinset_card', t]; simp [Set.indicator]

theorem average_count {X I : Type} [MeasurableSpace X] [Fintype I] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : I → Set X} {d n : ℕ} {a : ℝ}
    (size : Nat.card I = d) (meas : ∀ i, MeasurableSet (U i))
    (eqWitness : ∀ i, μ.real (U i) = a) (count : ∀ᵐ x ∂μ, {i | x ∈ U i}.ncard = n) :
    (d : ℝ) * a = n :=
  have h : Fintype.card I = d := Nat.card_eq_fintype_card.symm.trans size
  calc
    _ = ∑ _i : I, a := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, h]
    _ = ∑ i, ∫ x, (U i).indicator (1 : X → ℝ) x ∂μ :=
      Finset.sum_congr rfl fun i _ => (eqWitness i).symm.trans (integral_indicator_one (meas i)).symm
    _ = ∫ x, ∑ i, (U i).indicator (1 : X → ℝ) x ∂μ :=
      (integral_finsetSum _ (fun i _ => (integrable_const (1 : ℝ)).indicator (meas i))).symm
    _ = ∫ _x, (n : ℝ) ∂μ :=
      integral_congr_ae (count.mono fun x hx => (indicator_count U x).trans (congrArg (Nat.cast : ℕ → ℝ) hx))
    _ = _ := by simp

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}

theorem exact_mass (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∀ k C,
      (placesOver P ⟨p,hp⟩).real (event T ⟨p,hp⟩ (mask D h k C)) =
        ((selected Z p h k C).ncard : ℝ) / Module.finrank ℚ F :=
  ((mask_inertial tr h).and (eventually_count tr hh)).mono fun p good hp k C =>
    letI : Fintype (Weights.Field.Cosets F) := Fintype.ofFinite _
    let q : Nat.Primes := ⟨p,hp⟩
    let A := mask D h k C
    let U (c : Weights.Field.Cosets F) := event T q {σ | c.out⁻¹*(σ*c.out) ∈ A}
    have meas := mask_measurable D h k C
    have pos : 0 < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans (average_count (U := U) (count_degree F)
      (fun c => measurable_event T q (meas.preimage
        ((continuous_mul_const c.out).const_mul c.out⁻¹).measurable))
      (fun c => congrArg ENNReal.toReal (conjugate_law T q meas (good.1 hp k C) c.out))
      ((T.isFrobenius q).mono fun _ hv => good.2 hp _ hv k C)))

end OrdinaryGeometry.Cosets
end
end

/- NormBand -/
section
open Filter Real GaussianFoundations.Integers
open scoped Classical
noncomputable section
namespace OrdinaryReduction.PrimeData

variable {V : Type} (P : PrimeData V) {r t : ℝ}

def interval (r t : ℝ) : Finset Nat.Primes :=
  (primesIn (2*r) (t-r)).filter fun p => t-r < Real.log p

theorem mem_interval {p : Nat.Primes} :
    p ∈ interval r t ↔ |log p - t| < r := by
  rw [interval, Finset.mem_filter, mem_primesIn, Set.mem_Ico, abs_lt]
  constructor <;> intro h <;> constructor <;> first | linarith | constructor <;> linarith

theorem interval_weight (r t : ℝ) :
    ∑ p ∈ interval r t, log p / p ≤ log 4 * exp (2*r) :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => (weight_pos p).le)).trans (sum_primesIn_le _ _)

theorem eventually_interval {Q : Nat.Primes → Prop} (hq : ∀ᶠ p in cofinite, Q p) (r : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ p ∈ interval r t, Q p :=
  ((tendsto_atTop_add_const_right atTop (-r) tendsto_id).eventually (eventually_primesIn hq (2*r))).mono
    fun t ht p hp => ht p (by simpa only [id_eq, ← sub_eq_add_neg] using (Finset.mem_filter.mp hp).1)

def underlying (v : V) : Nat.Primes := ⟨P.prime v,P.isPrime v⟩

theorem mem_interval_iff (v : V) :
    P.underlying v ∈ interval r t ↔ v ∈ P.band r t :=
  mem_interval.trans
    ⟨fun h => Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ((Real.log_le_iff_le_exp (prime_pos (P.underlying v))).mp
        (by linarith [(abs_lt.mp h).2])),h⟩,
     fun h => (Finset.mem_filter.mp h).2⟩

def slice (S : Set V) (p : Nat.Primes) : Set V := {v | P.prime v = p ∧ v ∈ S}

theorem sliced (S : Set V) (r t : ℝ) :
    P.mass r S t = ∑ p ∈ interval r t, log p / p * ((P.slice S p).ncard / (P.degree : ℝ)) :=
  let A := (P.band r t).filter (· ∈ S)
  have he : P.mass r S t = ∑ v ∈ A, P.weight v := by
    unfold mass A
    rw [Finset.sum_filter]
    simp [Set.indicator]
  have maps (v) (hv : v ∈ A) : P.underlying v ∈ interval r t :=
    (P.mem_interval_iff v).mpr (Finset.mem_filter.mp hv).1
  have one (p : Nat.Primes) (hp : p ∈ interval r t) :
      ∑ v ∈ A with P.underlying v = p, P.weight v =
        log p / p * ((P.slice S p).ncard / (P.degree : ℝ)) :=
    let B := A.filter (fun v => P.underlying v = p)
    have eqWitness : P.slice S p = (B : Set V) :=
      Set.ext fun v =>
        ⟨fun h =>
          have hv : P.underlying v = p := Subtype.ext h.1
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨(P.mem_interval_iff v).mp (hv.symm ▸ hp),h.2⟩,hv⟩,
         fun h =>
          let ⟨hv,heq⟩ := Finset.mem_filter.mp (show v ∈ B from h)
          ⟨congrArg Subtype.val heq,(Finset.mem_filter.mp hv).2⟩⟩
    calc
      _ = ∑ _v ∈ B, log p / p / P.degree :=
        Finset.sum_congr rfl fun v hv =>
          have e : P.prime v = p := congrArg Subtype.val (Finset.mem_filter.mp hv).2
          by rw [weight, e]
      _ = _ := by rw [eqWitness, Set.ncard_coe_finset, Finset.sum_const, nsmul_eq_mul]; ring
  he.trans (((Finset.sum_fiberwise_of_maps_to maps P.weight).symm).trans
    (Finset.sum_congr rfl one))

end OrdinaryReduction.PrimeData
end
end

/- GridScales -/
section
open Filter Real
noncomputable section
namespace OrdinaryReduction.Grid

def size (t : ℝ) : ℕ := ⌊t / (2 * log 101)⌋₊

theorem log_lower : 1 ≤ log 101 :=
  (le_log_iff_exp_le (by norm_num)).mpr (exp_one_lt_d9.le.trans (by norm_num))

theorem size_tendsto : Tendsto size atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_id.atTop_div_const (show 0 < 2 * log 101 by linarith [log_lower]))

variable {t : ℝ} {N p k : ℕ}

theorem size_bounds (ht : 0 ≤ t) (hN : size t = N) :
    N * (2 * log 101) ≤ t ∧ t < ((N : ℝ) + 1) * (2 * log 101) :=
  have pos : 0 < 2 * log 101 := by linarith [log_lower]
  hN ▸ And.intro ((le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg ht pos.le)))
    ((div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _))

theorem prime_bounds (ht : 0 ≤ t) (hN : size t = N) (big : 3 ≤ N)
    (hk : 1 ≤ k) (hp : 0 < p) (band : |log p - k*t| ≤ 1) :
    (101 : ℝ)^(N+1) ≤ p ∧ (p : ℝ) ≤ (101 : ℝ)^(3*k*N) :=
  let ⟨hl,hu⟩ := size_bounds ht hN
  have large : (3 : ℝ) ≤ N := by exact_mod_cast big
  have one : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have upper : t + 1 ≤ 3 * N * log 101 :=
    by linarith [mul_le_mul_of_nonneg_right large (by linarith [log_lower] : 0 ≤ log 101),
        log_lower]
  have low : (N+1 : ℕ) * log (101 : ℝ) ≤ log p := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [(abs_le.mp band).1, le_mul_of_one_le_left ht one,
      mul_le_mul_of_nonneg_right large (by linarith [log_lower] : 0 ≤ log 101),log_lower]
  have high : log p ≤ (3*k*N : ℕ) * log (101 : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith [(abs_le.mp band).2,mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg k)]
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  ⟨(log_le_log_iff (by positivity) pp).mp (by rw [log_pow]; exact low),
   (log_le_log_iff pp (by positivity)).mp (by rw [log_pow]; exact high)⟩

theorem child_bounds (ht : 0 ≤ t) (hN : size t = N) (big : 3 ≤ N)
    (hp : 0 < p) (band : |log p - t| ≤ 1) :
    (101 : ℝ)^(N+1) ≤ p ∧ (p : ℝ) ≤ (101 : ℝ)^(3*N) :=
  by simpa only [mul_one] using prime_bounds ht hN big (k := 1) le_rfl hp (by simpa using band)

end OrdinaryReduction.Grid
end
end

/- PadicGrid -/
section
noncomputable section
namespace OrdinaryReduction.Grid

variable {p k n ℓ : ℕ} [Fact ℓ.Prime] {a : ℤ}

theorem reduce_grid {z : ℤ_[ℓ]} (hz : (p : ℤ_[ℓ])^k * z = a) (n : ℕ) :
    ∃ b j : ℤ, PadicInt.toZModPow n z = b ∧ (p : ℤ)^k * b = a + j*(ℓ^n : ℕ) :=
  let q := PadicInt.toZModPow (p := ℓ) n
  let ⟨b,hb⟩ := ZMod.intCast_surjective (q z)
  have he : (a : ZMod (ℓ^n)) = ((↑((p : ℤ)^k * b)) : ZMod (ℓ^n)) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hb, ← map_intCast q, ← hz,
      map_mul, map_pow, map_natCast]
  let ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  ⟨b,j,hb.symm, by linarith⟩

theorem padic_grid {z : ℤ_[ℓ]} (hp : p.Prime) (hk : k ≠ 0)
    (hz : (p : ℤ_[ℓ])^k * z = a) (ha : ¬ (p : ℤ)^k ∣ a)
    (n : ℕ) (x : ℝ) :
    ∃ (m : ℕ) (u b : ℤ), m < p^k ∧ PadicInt.toZModPow n z = b ∧
      |m * ((b : ℝ) / ℓ^n) - u - x| ≤ 1 / p + |(a : ℝ)| / ℓ^n :=
  let ⟨b,_j,hb,eqWitness⟩ := reduce_grid hz n
  let ⟨m,u,small,est⟩ := approximate hp hk (pow_pos (Fact.out : ℓ.Prime).pos n) eqWitness ha x
  ⟨m,u,b,small,hb,by simpa only [Nat.cast_pow] using est⟩

end OrdinaryReduction.Grid
end
end

/- PrecisionBound -/
section
noncomputable section
namespace OrdinaryReduction.Grid

def ratio (g h k : ℕ) := 3*k*(2*g+h+1)+10

theorem ratio_large (g h k : ℕ) : 10 ≤ ratio g h k := Nat.le_add_left _ _

variable {N k p q : ℕ} (g h : ℕ)

theorem exponent_child (hk : 1 ≤ k) (hn : 1 ≤ N) :
    3*N*(2*g+k*h)+(N+1) ≤ ratio g h k*N :=
  have t := Nat.mul_le_mul_left (3*N*(2*g)) hk
  have t' : 3*N*(2*g) ≤ 3*N*(2*g)*k := by simpa using t
  have t'' : 0 ≤ k*N := Nat.zero_le _
  by unfold ratio; linarith

theorem child_numerator (hk : 1 ≤ k) (hn : 1 ≤ N) (upper : (p : ℝ) ≤ 101^(3*N))
    {a : ℤ} (ha : |(a : ℝ)| ≤ (p : ℝ)^(2*g+k*h)) :
    |(a : ℝ)| * 101^(N+1) ≤ 101^(ratio g h k*N) :=
  calc
    _ ≤ ((101 : ℝ)^(3*N))^(2*g+k*h) * 101^(N+1) :=
      mul_le_mul_of_nonneg_right (ha.trans (pow_le_pow_left₀ (by positivity) upper _))
        (by positivity)
    _ = (101 : ℝ)^(3*N*(2*g+k*h)+(N+1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (exponent_child g h hk hn)

theorem grid_error {n : ℕ} {a : ℤ} (lower : (101 : ℝ)^(N+1) ≤ p)
    (bound : |(a : ℝ)| * 101^(N+1) ≤ 101^n) :
    1 / (p : ℝ) + |(a : ℝ)| / 101^n ≤ ((101 : ℝ)^N)⁻¹ :=
  have t : |(a : ℝ)| / 101^n ≤ 1 / 101^(N+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact bound
  calc
    _ ≤ 1 / 101^(N+1) + 1 / 101^(N+1) := add_le_add
      (one_div_le_one_div_of_le (by positivity) lower) t
    _ ≤ _ := by rw [pow_succ]; field_simp; norm_num

theorem parent_numerator {m : ℕ} (small : m < p^k) (child : (p : ℝ) ≤ 101^(3*N))
    (parent : (q : ℝ) ≤ 101^(3*k*N))
    {a : ℤ} (ha : |(a : ℝ)| ≤ (q : ℝ)^(2*g+h)) :
    |(m : ℝ) * a| / 101^(ratio g h k*N) ≤ ((101 : ℝ)^N)⁻¹ :=
  have t : (m : ℝ) ≤ (101^(3*N) : ℝ)^k :=
    le_trans (by exact_mod_cast small.le : (m : ℝ) ≤ p^k)
      (pow_le_pow_left₀ (by positivity) child _)
  have he : 3*N*k + 3*k*N*(2*g+h)+N ≤ ratio g h k*N := by unfold ratio; linarith
  by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ ((101 : ℝ)^(3*N))^k * ((101 : ℝ)^(3*k*N))^(2*g+h) * 101^N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul t (ha.trans (pow_le_pow_left₀ (by positivity) parent _))
            (abs_nonneg _) (by positivity)) (by positivity)
      _ = (101 : ℝ)^(3*N*k + 3*k*N*(2*g+h)+N) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) he

end OrdinaryReduction.Grid
end
end

/- GridCircle -/
section
open GaussianFoundations.SlidingFunctions
noncomputable section
namespace OrdinaryReduction.Grid

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {p q k n N m : ℕ} {a : ℤ}

theorem circle_error (u : ℤ) (x y : ℝ) :
    dist (m • (y : UnitAddCircle)) (x : UnitAddCircle) ≤ |m*y-u-x| :=
  have t : ((↑u : ℝ) : UnitAddCircle) = 0 :=
    by rw [AddCircle.coe_eq_zero_iff]; exact ⟨u,by rw [zsmul_eq_mul, mul_one]⟩
  have e : ((↑((m:ℝ)*y-u-x) : UnitAddCircle)) = m • (y : UnitAddCircle) - (x : UnitAddCircle) :=
    by rw [AddCircle.coe_sub, AddCircle.coe_sub, t, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  by rw [dist_eq_norm, ← e, ← Real.norm_eq_abs]; exact QuotientAddGroup.norm_mk_le_norm

theorem child_phase (g h : ℕ) {z : ℤ_[101]} (hp : p.Prime) (hk : 1 ≤ k)
    (hn : 1 ≤ N) (lower : (101 : ℝ)^(N+1) ≤ p) (upper : (p : ℝ) ≤ 101^(3*N))
    (hz : (p : ℤ_[101])^k * z = a) (ha : ¬ (p : ℤ)^k ∣ a)
    (bound : |(a : ℝ)| ≤ (p : ℝ)^(2*g+k*h)) (x : UnitAddCircle) :
    ∃ m : ℕ, m < p^k ∧ dist (fracPow (ratio g h k*N) (m • z)) x ≤ ((101 : ℝ)^N)⁻¹ :=
  let n := ratio g h k*N
  let ⟨y,e⟩ := QuotientAddGroup.mk_surjective x
  let ⟨m,u,b,small,eqWitness,est⟩ := padic_grid hp (Nat.ne_of_gt hk) hz ha n y
  have t : fracPow n z = (((b:ℝ) / 101^n : ℝ) : UnitAddCircle) :=
    by rw [fracPow_apply, eqWitness, ZMod.toAddCircle_intCast, Nat.cast_pow, Nat.cast_ofNat]
  have key := grid_error lower (child_numerator g h hk hn upper bound)
  ⟨m,small,by
    change dist (fracPow n (m • z)) x ≤ _
    rw [map_nsmul, t, ← e]
    exact (circle_error u y _).trans (est.trans key)⟩

theorem parent_phase (g h : ℕ) (small : m < p^k) (child : (p : ℝ) ≤ 101^(3*N))
    (parent : (q : ℝ) ≤ 101^(3*k*N))
    (bound : |(a : ℝ)| ≤ (q : ℝ)^(2*g+h)) :
    dist (fracPow (ratio g h k*N) (m • (a : ℤ_[101]))) 0 ≤ ((101 : ℝ)^N)⁻¹ :=
  let n := ratio g h k*N
  have t : dist (m • ((a / (101:ℝ)^n : ℝ) : UnitAddCircle)) 0 ≤
      |(m : ℝ)*a| / (101:ℝ)^n :=
    by simpa only [Int.cast_zero, AddCircle.coe_zero, sub_zero, ← mul_div_assoc,
      abs_div, abs_of_pos (show (0:ℝ)<101^n by positivity)] using
      (circle_error (m := m) 0 0 (a / 101^n))
  by
    rw [map_nsmul, fracPow_intCast, Nat.cast_ofNat]
    exact t.trans (parent_numerator g h small child parent bound)

end OrdinaryReduction.Grid
end
end

/- LabelMass -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData
open scoped ENNReal Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}

def labels (r t : ℝ) (A : ℕ → Set GalQ) : Set (PrimePlace L) :=
  {ω | ω.1 ∈ interval r t ∧ T.galois (T.θ ω) ∈ A ω.1}

theorem measurable_labels (r t : ℝ) {A : ℕ → Set GalQ} (meas : ∀ p, MeasurableSet (A p)) :
    MeasurableSet (labels T r t A) :=
  have eqWitness : labels T r t A = ⋃ p ∈ interval r t,
      {ω : PrimePlace L | ω.1 = p} ∩ (T.galois ∘ T.θ) ⁻¹' A p :=
    Set.ext fun ω =>
      ⟨fun hx => mem_iUnion₂.mpr ⟨ω.1,hx.1,rfl,hx.2⟩,
       fun hx =>
        let ⟨p,hp,e,a⟩ := mem_iUnion₂.mp hx
        have u : ω.1 = p := e
        ⟨u.symm ▸ hp, u.symm ▸ a⟩⟩
  eqWitness.symm ▸ MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ =>
    (measurable_fst (MeasurableSet.of_discrete (s := {p}))).inter
      ((meas p).preimage (T.galois.continuous.measurable.comp T.measurable_θ))

theorem label_weight (r t : ℝ) (A : ℕ → Set GalQ) :
    weights P (labels T r t A) =
      ∑ p ∈ interval r t, ENNReal.ofReal (Real.log p / p) * placesOver P p (event T p (A p)) :=
  have form (U : Set (PrimePlace L)) : weights P U =
      ∑' p : Nat.Primes, ENNReal.ofReal (Real.log p / p) * placesOver P p {v | (p,v) ∈ U} := by
    simp [weights, Measure.sum_apply_of_countable,
      (measurableEmbedding_prodMk_left _).map_apply, preimage]
  by
    rw [form, tsum_eq_sum (s := interval r t) (fun p hp => by simp [labels,hp])]
    exact Finset.sum_congr rfl fun p hp => by simp [labels,hp,event]

theorem label_finite (r t : ℝ) (A : ℕ → Set GalQ) :
    weights P (labels T r t A) ≠ ∞ :=
  by
    rw [label_weight]
    exact (ENNReal.sum_ne_top.mpr fun p _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

theorem label_real (r t : ℝ) (A : ℕ → Set GalQ) :
    (weights P).real (labels T r t A) =
      ∑ p ∈ interval r t, Real.log p / p * (placesOver P p).real (event T p (A p)) := by
  rw [Measure.real, label_weight, ENNReal.toReal_sum (fun p _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun p _ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos p).le]; rfl

theorem mass_of_slice {V : Type} (Q : OrdinaryReduction.PrimeData V)
    (r : ℝ) (A : ℕ → Set GalQ) (S : Set V)
    (he : ∀ᶠ p : Nat.Primes in cofinite, (placesOver P p).real (event T p (A p)) =
        ((Q.slice S p).ncard : ℝ) / (Q.degree : ℝ)) :
    ∀ᶠ t : ℝ in atTop, (weights P).real (labels T r t A) = Q.mass r S t :=
  (eventually_interval he r).mono fun t ht => by
    rw [label_real, Q.sliced]
    exact Finset.sum_congr rfl fun p hp => congrArg (Real.log p / p * ·) (ht p hp)

theorem slice_eq (Z : Labels F g) (p : Nat.Primes) (h k : ℕ) (C : ℕ → Set ℤ) :
    Z.primes.slice {v | (Z.L v).coefficient h k ∈ C (absNorm v.val)} p =
      selected Z p h k (C p) :=
  Set.ext fun v => show (absNorm v.val = p ∧ (Z.L v).coefficient h k ∈ C (absNorm v.val)) ↔
    (absNorm v.val = p ∧ (Z.L v).coefficient h k ∈ C p) from
      and_congr_right fun e => iff_of_eq (congrArg (fun q => (Z.L v).coefficient h k ∈ C q) e)

theorem label_mass (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (r : ℝ) (k : ℕ) (C : ℕ → Set ℤ) :
    ∀ᶠ t : ℝ in atTop,
      (weights P).real (labels T r t (fun p => mask D h k (C p))) =
        Z.primes.mass r {v | (Z.L v).coefficient h k ∈ C (absNorm v.val)} t :=
  have co : Tendsto (fun p : Nat.Primes => (p : ℕ)) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
  mass_of_slice T Z.primes r (fun p => mask D h k (C p))
    {v | (Z.L v).coefficient h k ∈ C (absNorm v.val)}
    ((co.eventually (exact_mass T tr hh)).mono fun p hp => by
      rw [slice_eq]
      exact hp p.property k (C p))

end OrdinaryGeometry.Cosets
end
end

/- CyclotomicAction -/
section
open GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open Weights.Field Filter Matrix Module
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def cyclo : GalQ →ₜ* ℤ_[101]ˣ :=
  ⟨(cyclotomicCharacter Qbar 101).comp (MulSemiringAction.toRingAut GalQ Qbar),
    cyclotomicCharacter.continuous 101 ℚ Qbar⟩

variable {p : ℕ} {σ : GalQ}

theorem cyclo_frob (hp : p.Prime) (ne : p ≠ 101) (h : IsFrobenius p σ) :
    (cyclo σ).val = (p : ℤ_[101]) :=
  let ⟨v,e⟩ := exists_below ℚ hp
  have t := χ_frobeniusAt (ℓ := 101) (e.trans_ne ne)
    ((isFrobeniusAt_rat v σ).mpr (e.symm ▸ h))
  Subtype.ext (show Weights.Statement.χ 101 σ = ((p : ℤ_[101]) : ℚ_[101]) from
    by rw [t, placeNorm_rat_eq_below, e, PadicInt.coe_natCast])

theorem cyclo_inertia (hp : p.Prime) (ne : p ≠ 101) (h : InInertia p σ) :
    cyclo σ = 1 :=
  let ⟨v,e⟩ := exists_below ℚ hp
  have t := χ_inertiaAt (ℓ := 101) (e.trans_ne ne)
    ((isInertiaAt_rat v σ).mpr (e.symm ▸ h))
  Units.ext (Subtype.ext t)

theorem cyclo_unramified (hp : p.Prime) (ne : p ≠ 101) (h : σ ∈ inertia p) :
    cyclo σ = 1 :=
  map_inertia cyclo (fun _ => cyclo_inertia hp ne) h

theorem cyclo_mod (hp : p.Prime) (ne : p ≠ 101) (h : IsFrobMod p σ) :
    (cyclo σ).val = (p : ℤ_[101]) :=
  let ⟨τ,ht,hi⟩ := h
  have eqWitness : cyclo σ = cyclo τ := by
    rw [← mul_inv_cancel_left τ σ, map_mul, cyclo_unramified hp ne hi, mul_one]
  (congrArg Units.val eqWitness).trans (cyclo_frob hp ne ht)

def scalar : GalQ →ₜ* ℤ_[101] :=
  ⟨{ toFun := fun x => (↑(cyclo x)⁻¹ : ℤ_[101])
     map_one' := by simp
     map_mul' := fun a b => by rw [map_mul, _root_.mul_inv_rev, Units.val_mul, mul_comm] },
    Units.continuous_val.comp (continuous_inv.comp cyclo.continuous)⟩

theorem scalar_eq (x : GalQ) : (cyclo x).val * scalar x = 1 :=
  Units.mul_inv (cyclo x)

theorem scalar_ne_zero (x : GalQ) : scalar x ≠ 0 :=
  ((cyclo x)⁻¹).ne_zero

theorem scalar_mod (hp : p.Prime) (ne : p ≠ 101) (h : IsFrobMod p σ) :
    (p : ℤ_[101]) * scalar σ = 1 :=
  by rw [← cyclo_mod hp ne h]; exact scalar_eq σ

variable (M : Coefs 101)

def twistedAction : GalQ →ₜ* Matrix (Fin M.s) (Fin M.s) ℤ_[101] :=
  ⟨{ toFun := fun σ => scalar σ • M.act σ
     map_one' := by simp
     map_mul' := fun a b => by rw [map_mul, map_mul, smul_mul_assoc, mul_smul_comm, mul_smul] },
    scalar.continuous.smul M.act.continuous⟩

theorem twisted_unramified :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ u ∈ inertia p, twistedAction M u = 1 :=
  (M.unramified.and (eventually_gt_atTop 101)).mono fun _ e prime u hu =>
    have t : scalar u = 1 := by
      change (↑(cyclo u)⁻¹ : ℤ_[101]) = 1
      rw [cyclo_unramified prime e.2.ne' hu, inv_one]; rfl
    by
      change scalar u • M.act u = _
      rw [t, one_smul, e.1 prime u hu]

end OrdinaryGeometry.Cosets
end
end

/- TwistedCoefficients -/
section
open GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open Matrix Module Filter
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable (M : Coefs 101)

theorem span_twisted :
    Submodule.span ℤ_[101] (Set.range fun σ => twistedAction M σ *ᵥ M.f) = ⊤ :=
  let S := Submodule.span ℤ_[101] (Set.range fun σ => twistedAction M σ *ᵥ M.f)
  have le : Submodule.span ℤ_[101] (Set.range fun σ => M.act σ *ᵥ M.f) ≤ S :=
    Submodule.span_le.mpr fun _ ⟨σ,e⟩ =>
      have t : twistedAction M σ *ᵥ M.f ∈ S :=
        Submodule.subset_span (Set.mem_range_self σ)
      have eqWitness : (cyclo σ).val • (twistedAction M σ *ᵥ M.f) = M.act σ *ᵥ M.f :=
        by
          change (cyclo σ).val • ((scalar σ • M.act σ) *ᵥ M.f) = _
          rw [Matrix.smul_mulVec, smul_smul, scalar_eq, one_smul]
      (eqWitness.trans e) ▸ S.smul_mem (cyclo σ).val t
  top_unique (M.span_f ▸ le)

theorem vec_twisted (u : Fin M.s → ℤ_[101]) (σ : GalQ) :
    u ᵥ* twistedAction M σ = scalar σ • (u ᵥ* M.act σ) :=
  Matrix.vecMul_smul _ _ _

def adjusted : Coefs 101 where
  s := M.s
  act := twistedAction M
  unramified := twisted_unramified M
  f := M.f
  span_f := span_twisted M
  t := M.t
  type := M.type
  independent := M.independent
  faithful x eqWitness := M.faithful x fun σ =>
    have t : (M.type 0 ᵥ* twistedAction M σ) ⬝ᵥ x = 0 := eqWitness σ
    by
      rw [vec_twisted, smul_dotProduct, smul_eq_mul] at t
      exact (mul_eq_zero.mp t).resolve_left (scalar_ne_zero σ)

theorem adjusted_form (i : M.TypeIndex) (σ : GalQ) :
    (adjusted M).form i σ = scalar σ • M.form i σ :=
  vec_twisted M _ _

theorem form_translate (i : M.TypeIndex) (σ τ : GalQ) :
    M.form i σ ⬝ᵥ (M.act τ *ᵥ M.f) = M.form i (σ*τ) ⬝ᵥ M.f :=
  by rw [Coefs.form, dotProduct_mulVec, vecMul_vecMul, ← map_mul]; rfl

theorem adjusted_read (i : M.TypeIndex) (σ τ : GalQ) :
    (adjusted M).form i σ ⬝ᵥ ((adjusted M).act τ *ᵥ (adjusted M).f) =
      scalar (σ*τ) * (M.form i (σ*τ) ⬝ᵥ M.f) := by
  exact (form_translate (adjusted M) i σ τ).trans
    ((congrArg (fun u => u ⬝ᵥ M.f) (adjusted_form M i (σ*τ))).trans
      (smul_dotProduct (scalar (σ*τ)) (M.form i (σ*τ)) M.f))

end OrdinaryGeometry.Cosets
end
end

/- CalibratedRead -/
section
open NumberField Filter GaussianFoundations.Motives Weights.Field Module Matrix
open MainClauses.AbelianCuspForms OrdinaryGeometry.Fibre OrdinaryGeometry.Translates
open OrdinaryReduction.WeilData
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
variable {D : Lattice.Data B g} {Z : Labels F g} {h k p : ℕ}

def RegularAt (D : Lattice.Data B g) (h p : ℕ) : Prop :=
  p ≠ 101 ∧ ∀ σ, IsFrobMod p σ → ∀ k C, σ ∈ mask D h k C →
    ∃ a : ℤ, a ∈ C ∧ kernelFunction D h (σ^k) = a ∧ |(a : ℝ)| ≤ (p : ℝ)^(2*g+k*h)

theorem eventually_regular (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g) :
    ∀ᶠ p : ℕ in atTop, p.Prime → RegularAt D h p :=
  ((eventually_gt_atTop 101).and ((mask_inertial tr h).and (eventually_kept Z))).mono
    fun p e hp => ⟨e.1.ne',fun σ hf k C obs =>
      let ⟨a,ha,ea⟩ := obs.2
      let ⟨τ,ht,hi⟩ := hf
      have m : τ ∈ mask D h k {a} :=
        (e.2.1 hp k {a} τ σ hi).mp ⟨obs.1,a,rfl,ea⟩
      let ⟨γ,eqWitness⟩ := m.1
      let ⟨v,norm,hv⟩ := of_isFrobenius_toQ (K := F) (σ := γ) hp (eqWitness.symm ▸ ht)
      let w : kept g Z.D := ⟨v,e.2.2 hp v norm⟩
      have read : (Z.L w).coefficient h k = a :=
        (mask_at tr hh w γ hv k {a}).mp (eqWitness.symm ▸ m)
      have bound := (Z.L w).coefficient_pow_bound h k
      ⟨a,ha,ea,by rw [read, show absNorm w.val = p from norm] at bound; exact bound⟩⟩

def quotientReading (D : Lattice.Data B g) (h : ℕ) (σ : GalQ) : ℤ_[101] :=
  scalar σ * kernelFunction D h σ

theorem read_child {σ : GalQ} (hp : p.Prime) (reg : RegularAt D h p)
    (hf : IsFrobMod p σ)
    (mem : σ ∈ mask D h k {a | ¬ (p : ℤ)^k ∣ a}) :
    ∃ a : ℤ, ¬ (p : ℤ)^k ∣ a ∧
      (p : ℤ_[101])^k * quotientReading D h (σ^k) = a ∧ |(a : ℝ)| ≤ (p : ℝ)^(2*g+k*h) :=
  let ⟨a,ha,ea,bd⟩ := reg.2 σ hf k {a | ¬ (p : ℤ)^k ∣ a} mem
  ⟨a,ha,by rw [quotientReading, ea, map_pow, ← mul_assoc, ← mul_pow,
    scalar_mod hp reg.1 hf, one_pow, one_mul],bd⟩

theorem read_parent {σ : GalQ} (hp : p.Prime) (reg : RegularAt D h p)
    (hf : IsFrobMod p σ) (mem : σ ∈ mask D h 1 {a | (p : ℤ) ∣ a}) :
    ∃ b : ℤ, quotientReading D h σ = b ∧ |(b : ℝ)| ≤ (p : ℝ)^(2*g+h) :=
  let ⟨a,⟨b,eqWitness⟩,ea,bd⟩ := reg.2 σ hf 1 {a | (p : ℤ) ∣ a} mem
  have t : |(b : ℝ)| ≤ |(a : ℝ)| := by
    rw [eqWitness, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    exact le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hp.one_lt.le)
  ⟨b,by
     rw [pow_one] at ea
     rw [quotientReading, ea, eqWitness, Int.cast_mul, Int.cast_natCast, ← mul_assoc, mul_comm _ (p : ℤ_[101]),
       scalar_mod hp reg.1 hf, one_mul],
    t.trans (by simpa only [one_mul] using bd)⟩

end OrdinaryGeometry.Cosets
end
end

/- WindowLabels -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData
open scoped ENNReal Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


def parent (D : Lattice.Data B g) (h : ℕ) (r t : ℝ) :=
  labels T r t fun p => mask D h 1 {a | (p : ℤ) ∣ a}

def child (D : Lattice.Data B g) (h k : ℕ) (r t : ℝ) :=
  labels T r t fun p => mask D h k {a | ¬ (p : ℤ)^k ∣ a}

theorem measurable_parent (D : Lattice.Data B g) (h : ℕ) (r t : ℝ) :
    MeasurableSet (parent T D h r t) :=
  measurable_labels T r t (fun p => mask_measurable D h 1 {a | (p : ℤ) ∣ a})

theorem measurable_child (D : Lattice.Data B g) (h k : ℕ) (r t : ℝ) :
    MeasurableSet (child T D h k r t) :=
  measurable_labels T r t (fun p => mask_measurable D h k {a | ¬ (p : ℤ)^k ∣ a})

theorem parent_mass (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g) (r : ℝ) :
    ∀ᶠ t : ℝ in atTop, (weights P).real (parent T D h r t) =
      Z.primes.mass r (Z.primes.integral h 1) t :=
  have eqWitness : Z.primes.integral h 1 =
      {v | (absNorm v.val : ℤ) ∣ (Z.L v).coefficient h 1} :=
    Set.ext fun v => show (absNorm v.val : ℤ)^1 ∣ (Z.L v).coefficient h 1 ↔ _ from
      by simp only [pow_one]; rfl
  by rw [eqWitness]; exact label_mass T tr hh r 1 (fun p => {a | (p : ℤ) ∣ a})

theorem child_mass (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g) (r : ℝ) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, (weights P).real (child T D h k r t) =
      Z.primes.mass r (Z.primes.integral h k)ᶜ t :=
  label_mass T tr hh r k (fun p => {a | ¬ (p : ℤ)^k ∣ a})

theorem ae_frob : ∀ᵐ ω ∂weights P, IsFrobMod ω.1 (T.galois (T.θ ω)) :=
  have e (U : Set (PrimePlace L)) : weights P U =
      ∑' p : Nat.Primes, ENNReal.ofReal (Real.log p / p) * placesOver P p {v | (p,v) ∈ U} := by
    simp [weights, Measure.sum_apply_of_countable,
      (measurableEmbedding_prodMk_left _).map_apply, preimage]
  by
    rw [ae_iff,e]
    exact ENNReal.tsum_eq_zero.mpr fun p =>
      mul_eq_zero_of_right _ (ae_iff.mp (T.isFrobenius p))

def inBand (Y : Flow) (F : Type) [Field F] [NumberField F]
    (γ : Y →ₜ* GalQ) (r t : ℝ) : Set Y :=
  {z | γ z ∈ subgroup F ∧ |Y.pos z - t| < r}

theorem band_open (r t : ℝ) :
    IsOpen (inBand Y F T.galois r t) :=
  ((clopen F).2.preimage T.galois.continuous).inter
    (isOpen_lt (Y.continuous_pos.sub continuous_const).abs continuous_const)

end OrdinaryGeometry.Cosets
end
end

/- GateRead -/
section
open GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open Matrix Module Filter NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.Grid OrdinaryGeometry.Translates
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
variable {D : Lattice.Data B g} {Z : Labels F g} {h r : ℕ}
    (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin r) ℤ_[101] (lattice (kernelFunction D h)))

def entry (M : Coefs 101) (σ τ : GalQ) : ℤ_[101] :=
  M.form 0 σ ⬝ᵥ (M.act τ *ᵥ M.f)

theorem entry_value (σ τ : GalQ) :
    entry (adjusted (system tr hh b)) σ τ = quotientReading D h (σ*τ) :=
  (adjusted_read (system tr hh b) 0 σ τ).trans
    (congrArg (scalar (σ*τ) * ·) (form_value tr hh b (σ*τ) 0))

theorem off_block {σ τ : GalQ} (ho : σ ∉ subgroup F) (ht : τ ∈ subgroup F) :
    entry (adjusted (system tr hh b)) σ τ = 0 :=
  have t := mt ((subgroup F).mul_mem_cancel_right ht).mp ho
  by rw [entry_value, quotientReading, kernelFunction, character_off _ _ _ t, mul_zero]

variable {σ : GalQ} {p q k N m : ℕ}

theorem gate_parent (hp : q.Prime) (reg : RegularAt D h q)
    (hf : IsFrobMod q σ) (mem : σ ∈ mask D h 1 {a | (q : ℤ) ∣ a})
    (small : m < p^k) (child : (p : ℝ) ≤ 101^(3*N)) (parent : (q : ℝ) ≤ 101^(3*k*N))
    (τ : GalQ) :
    dist (fracPow (ratio g h k*N)
      (m • entry (adjusted (system tr hh b)) (σ*τ⁻¹) τ)) 0 ≤ ((101 : ℝ)^N)⁻¹ :=
  let ⟨a,ea,bd⟩ := read_parent hp reg hf mem
  by
    rw [entry_value, inv_mul_cancel_right, ea]
    exact parent_phase g h small child parent bd

theorem gate_child (hp : p.Prime) (reg : RegularAt D h p)
    (hf : IsFrobMod p σ) (mem : σ ∈ mask D h k {a | ¬ (p : ℤ)^k ∣ a})
    (hk : 1 ≤ k) (hn : 1 ≤ N)
    (lower : (101 : ℝ)^(N+1) ≤ p) (upper : (p : ℝ) ≤ 101^(3*N))
    (τ : GalQ) (x : UnitAddCircle) :
    ∃ m : ℕ, m < p^k ∧ dist (fracPow (ratio g h k*N)
      (m • entry (adjusted (system tr hh b)) (σ*τ⁻¹) (τ*σ^(k-1)))) x ≤ ((101 : ℝ)^N)⁻¹ :=
  let ⟨a,ha,ea,bd⟩ := read_child hp reg hf mem
  have t : σ*τ⁻¹ * (τ*σ^(k-1)) = σ^k :=
    by rw [← mul_assoc, inv_mul_cancel_right, ← pow_succ', Nat.sub_add_cancel hk]
  by
    simp only [entry_value,t]
    exact child_phase g h hp hk hn lower upper ea ha bd x

end OrdinaryGeometry.Cosets
end
end

/- WindowShift -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData
open scoped ENNReal Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}

theorem radius_small (hk : 1 ≤ k) (hr : r ≤ 1/(100*k)) :
    r ≤ 1/100 :=
  hr.trans (one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr hk)))

theorem translate_pos {a b : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (ha : |a - t| < r) (hb : |b - t| < r) :
    |a + (↑(k-1 : ℕ) : ℝ)*b - k*t| < 1 / 8 :=
  have t1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have t2 : 100*(k : ℝ) > 0 := by linarith
  have t3 := (le_div_iff₀ t2).mp hr
  have q : ∀ x : ℝ, x < r → ((k : ℝ)-1)*x ≤ (k-1)*r :=
    fun x hx => mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr t1)
  by
    rw [Nat.cast_sub hk, Nat.cast_one, abs_lt]
    constructor <;> linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2, q _
      (abs_lt.mp hb).2, q (t-b) (by linarith [(abs_lt.mp hb).1])]

theorem translate_band (hk : 1 ≤ k) (hr : r ≤ 1/(100*k)) {z : Y} {ω : PrimePlace L}
    (hz : z ∈ inBand Y F T.galois r t) (ho : ω ∈ child T D h k r t) :
    z * T.θ ω ^ (k-1) ∈ inBand Y F T.galois (1/8) (k*t) :=
  ⟨by
    rw [map_mul, map_pow]
    exact (subgroup F).mul_mem hz.1 ((subgroup F).pow_mem ho.2.1 _),
   by
     rw [Y.pos_mul, Y.pos_pow, T.pos_θ]
     exact translate_pos hk hr hz.2 (mem_interval.mp ho.1)⟩

theorem band_test {σ : GalQ} (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    {z : Y} {ω : PrimePlace L} (hz : z ∈ inBand Y F T.galois (1/8) t)
    (p : ω.1 ∈ interval r t) (e : T.galois (T.θ ω) = σ) (hs : σ ∈ subgroup F) :
    T.galois (T.θ ω * z⁻¹) ∈ subgroup F ∧
      |Real.log ω.1 - Y.pos z| < 1/4 :=
  have u := radius_small hk hr
  have a := abs_lt.mp (mem_interval.mp p)
  have b := abs_lt.mp hz.2
  ⟨by rw [map_mul,map_inv,e]; exact (subgroup F).mul_mem hs ((subgroup F).inv_mem hz.1),
    abs_lt.mpr ⟨by linarith,by linarith⟩⟩

end OrdinaryGeometry.Cosets
end
end

/- FrameBasis -/
section
open Module
noncomputable section
namespace OrdinaryGeometry.Frames

variable {R A : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]
    {s : ℕ} (W : A → Fin s → R) (d : R)

def generators : A ⊕ Fin s → Fin s → R :=
  Sum.elim W (fun j => Pi.single j d)

def hull : Submodule R (Fin s → R) := Submodule.span R (Set.range (generators W d))

def gen (x : A ⊕ Fin s) : hull W d :=
  ⟨generators W d x, Submodule.subset_span (Set.mem_range_self x)⟩

abbrev unitRow (i : Fin s) : hull W d := gen W d (.inr i)
abbrev chosen (i : A) : hull W d := gen W d (.inl i)

theorem hull_rank (hd : d ≠ 0) : finrank R (hull W d) = s :=
  have t : LinearIndependent R (fun i : Fin s => Pi.single i d) :=
    Pi.linearIndependent_single_of_ne_zero (fun _ => hd)
  have ind : LinearIndependent R (unitRow W d) :=
    LinearIndependent.of_comp (hull W d).subtype t
  le_antisymm (by simpa using (hull W d).finrank_le)
    (by simpa only [Fintype.card_fin] using ind.fintype_card_le_finrank)

theorem generator_basis [Finite A] (hd : d ≠ 0) :
    ∃ (a : Fin s → A ⊕ Fin s) (b : Basis (Fin s) R (hull W d)), ∀ i, b i = gen W d (a i) :=
  have hi (x) : generators W d x ∈ hull W d := (gen W d x).property
  have sp : Submodule.span R (Set.range (gen W d)) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff (hull W d) hi).mpr rfl
  letI : Module.Finite R (hull W d) := inferInstance
  letI : Module.FinitePresentation R (hull W d) := Module.finitePresentation_of_finite _ _
  let ⟨κ,a,b,eqWitness⟩ := Module.exists_basis_of_span_of_flat (gen W d) sp
  have inj : Function.Injective a := fun i j h =>
    b.injective ((eqWitness i).trans ((congrArg (gen W d) h).trans (eqWitness j).symm))
  letI : Finite κ := Finite.of_injective _ inj
  letI : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin s := Fintype.equivFinOfCardEq
    ((finrank_eq_card_basis b).symm.trans (hull_rank W d hd))
  ⟨a ∘ e.symm,b.reindex e,fun i => (Basis.reindex_apply _ _ i).trans (eqWitness _)⟩

end OrdinaryGeometry.Frames
end
end

/- GeneratorChoice -/
section
open Module
noncomputable section
namespace OrdinaryGeometry.Frames

variable {R A : Type} [CommRing R] {s : ℕ} (W : A → Fin s → R) (d : R)

theorem expand_dummy (x : Fin s → R) :
    (↑(∑ j, x j • unitRow W d j) : Fin s → R) = d • x :=
  funext fun i => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, unitRow, gen,
      generators, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [Pi.single_apply,mul_comm]

theorem test_row (b : Basis (Fin s) R (hull W d)) {i j : Fin s}
    (hi : b i = unitRow W d j) :
    ∃ v : Fin s → R, v j = 1 ∧ ∀ a, d ∣ W a ⬝ᵥ v :=
  let v (k) := b.equivFun (unitRow W d k) i
  have one : v j = 1 := by
    change b.equivFun (unitRow W d j) i = 1
    rw [← hi, Basis.equivFun_self, ite_eq_left rfl]
  have dvd (a) : d ∣ W a ⬝ᵥ v :=
    have eqWitness : ∑ k, W a k • unitRow W d k = d • chosen W d a :=
      Subtype.ext (expand_dummy W d (W a))
    have ev := congrArg (fun z => b.equivFun z i) eqWitness
    ⟨b.equivFun (chosen W d a) i, by
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
        dotProduct] using ev⟩
  ⟨v,one,dvd⟩

def Detects : Prop :=
  ∀ v : Fin s → R, (∃ i, v i = 1) → ∃ a : A, ¬ d ∣ W a ⬝ᵥ v

variable [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]

theorem select_basis [Finite A] (hd : d ≠ 0) (det : Detects W d) :
    ∃ (a : Fin s → A) (b : Basis (Fin s) R (hull W d)), ∀ i, b i = chosen W d (a i) :=
  let ⟨f,b,h⟩ := generator_basis W d hd
  have good (i : Fin s) : ∃ a, b i = chosen W d a :=
    match he : f i with
    | .inl a => ⟨a,(h i).trans (congrArg (gen W d) he)⟩
    | .inr j =>
      have hi : b i = unitRow W d j := (h i).trans (congrArg (gen W d) he)
      let ⟨v,hv,dvd⟩ := test_row W d b hi
      let ⟨a,ha⟩ := det v ⟨j,hv⟩
      False.elim (ha (dvd a))
  ⟨fun i => (good i).choose,b,fun i => (good i).choose_spec⟩

end OrdinaryGeometry.Frames
end
end

/- SelectFrame -/
section
open Module
noncomputable section
namespace OrdinaryGeometry.Frames

variable {R A : Type} [CommRing R] {s : ℕ} (W : A → Fin s → R) (d : R)

structure Pick (a : Fin s → A) : Prop where
  inj : Function.Injective a
  independent : LinearIndependent R (W ∘ a)
  covers (u : Fin s → R) : ∃ t : Fin s → R, d • u = ∑ j, t j • W (a j)

theorem pick_basis [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R] [Finite A]
    (hd : d ≠ 0) (det : Detects W d) :
    ∃ a : Fin s → A, Pick W d a :=
  let ⟨a,b,eqWitness⟩ := select_basis W d hd det
  have v (i) : (b i).val = W (a i) := congrArg Subtype.val (eqWitness i)
  have f : W ∘ a = (hull W d).subtype ∘ b := funext fun i => (v i).symm
  have inj : Function.Injective a :=
    fun i j he => b.injective (Subtype.ext ((v i).trans ((congrArg W he).trans (v j).symm)))
  have ind : LinearIndependent R (W ∘ a) := f.symm ▸
    b.linearIndependent.map' (hull W d).subtype (Submodule.ker_subtype _)
  have cover (u : Fin s → R) : ∃ t : Fin s → R, d • u = ∑ j, t j • W (a j) :=
    let x := ∑ j, u j • unitRow W d j
    have t := congrArg (fun z : hull W d => z.val) (b.sum_equivFun x)
    ⟨b.equivFun x,(expand_dummy W d u).symm.trans (by
      simpa only [x, Submodule.coe_sum, Submodule.coe_smul, v] using t.symm)⟩
  ⟨a,inj,ind,cover⟩

theorem Pick.perturb {a : Fin s → A} (h : Pick W d a) (c : R) (i : Fin s)
    (u : Fin s → R) (e : ∀ j, c*d ∣ u j - W (a i) j) :
    ∃ t : Fin s → R, u = W (a i) + ∑ j, (c*t j) • W (a j) :=
  let x (j) := (e j).choose
  have eqWitness : u - W (a i) = c • d • x := funext fun j =>
    by rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]; exact (e j).choose_spec
  let ⟨t,ht⟩ := h.covers x
  ⟨t,by
    exact sub_eq_iff_eq_add'.mp (eqWitness.trans (by rw [ht, Finset.smul_sum]; simp only [smul_smul]))⟩

end OrdinaryGeometry.Frames
end
end

/- UniformUpper -/
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace OrdinaryGeometry.Vanishing

variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι]

theorem normalized_compact :
    IsCompact {v : ι → ℤ_[p] | ∃ i, v i = 1} :=
  have t : {v : ι → ℤ_[p] | ∃ i, v i = 1} = ⋃ i, {v | v i = 1} := by ext; simp
  t.symm ▸ (isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_apply i) continuous_const).isCompact

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

theorem small_tendsto_zeros {S : Set X} (hs : MeasurableSet S) {W : X → ι → ℤ_[p]}
    (cw : Continuous W) (v : ι → ℤ_[p]) :
    Tendsto (μ ∘ small S W v) atTop (𝓝 (μ {x | x ∈ S ∧ W x ⬝ᵥ v = 0})) :=
  have ct : Continuous fun x => W x ⬝ᵥ v := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp cw).mul continuous_const
  have meas (n) : MeasurableSet (small S W v n) :=
    hs.inter (isClosed_eq ((continuous_reduction n).comp ct) continuous_const).measurableSet
  have q := tendsto_measure_iInter_atTop
    (s := small S W v) (μ := μ) (fun n => (meas n).nullMeasurableSet) (small_anti S W v)
    ⟨0,measure_ne_top _ _⟩
  by simpa only [small_limit] using q

theorem uniform_upper {S : Set X} (hs : MeasurableSet S) {W : X → ι → ℤ_[p]}
    (cw : Continuous W) {C : Set (ι → ℤ_[p])} (hc : IsCompact C)
    {ε : ℝ≥0∞} (hz : ∀ v ∈ C, μ {x | x ∈ S ∧ W x ⬝ᵥ v = 0} < ε) :
    ∀ᶠ n in atTop, ∀ v ∈ C, μ (small S W v n) < ε :=
  let U (n : ℕ) := {v | μ (small S W v n) < ε}
  have op (n) : IsOpen (U n) := isOpen_iff_mem_nhds.mpr fun v hv =>
    (near_small S W v n).mono fun u hu => show μ (small S W u n) < ε from hu.symm ▸ hv
  have cover : C ⊆ ⋃ n, U n := fun v hv =>
    let ⟨n,h⟩ := ((small_tendsto_zeros μ hs cw v).eventually_lt_const (hz v hv)).exists
    Set.mem_iUnion.mpr ⟨n,h⟩
  let ⟨t,sub⟩ := hc.elim_finite_subcover U op cover
  (eventually_ge_atTop (t.sup id)).mono fun _ hn v hv =>
    let ⟨_i,hi,hu⟩ := Set.mem_iUnion₂.mp (sub hv)
    (measure_mono (small_anti S W v ((Finset.le_sup (f := id) hi).trans hn))).trans_lt hu

end OrdinaryGeometry.Vanishing
end
end

/- GlobalNull -/
section
open MeasureTheory MeasureTheory.Measure Module Matrix Filter
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Translates

variable {G R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [T2Space R] {H : Subgroup G} {f : H → R}

theorem zero_bound (μ : Measure G) [IsFiniteMeasure μ]
    [InnerRegularCompactLTTop μ] [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (closed : IsClosed (H : Set G)) (cont : Continuous (extend H f))
    (hu : uniqueOpen f) (b : Basis ι R (lattice (extend H f)))
    (v : ι → R) (ne : v ≠ 0) :
    μ {x | row b x ⬝ᵥ v = 0} ≤ μ (H : Set G)ᶜ :=
  let z := b.equivFun.symm v
  have t (x : G) : row b x ⬝ᵥ v = z.val x :=
    by simpa only [z, LinearEquiv.apply_symm_apply] using evaluate b x z
  have nz : z.val ≠ 0 :=
    fun e => ne (by simpa only [z, LinearEquiv.apply_symm_apply, map_zero] using congrArg b.equivFun (show z = 0 from Subtype.ext e))
  let ⟨x,hx⟩ := Function.ne_iff.mp nz
  have h : read H x⁻¹ z.val ≠ 0 := fun e => hx (by
    simpa [read] using congrFun e 1)
  have nul := block_null μ closed cont hu b z x⁻¹ h
  have sub : {y | row b y ⬝ᵥ v = 0} ⊆
      ((fun y => y*x⁻¹) ⁻¹' (H : Set G)ᶜ) ∪ {y | y*x⁻¹ ∈ H ∧ z.val y = 0} :=
    fun y hy => or_iff_not_imp_left.mpr fun no =>
      ⟨Classical.byContradiction no,(t y).symm.trans hy⟩
  (measure_mono sub).trans ((measure_union_le _ _).trans_eq (by
    rw [nul, add_zero, measure_preimage_mul_right]))

end OrdinaryGeometry.Translates
end
end

/- FramePartition -/
section
open Set OrdinaryGeometry.Vanishing Filter
open scoped Topology
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Frames

variable {X : Type} [TopologicalSpace X] {s p : ℕ} [Fact p.Prime]

def code (S : Set X) (W : X → Fin s → ℤ_[p]) (n : ℕ) (x : X) :
    Bool × (Fin s → ZMod (p^(n+1))) :=
  (decide (x ∈ S),PadicInt.toZModPow (n+1) ∘ W x)

structure Partition (S : Set X) (W : X → Fin s → ℤ_[p]) (n : ℕ) where
  size : ℕ
  cell : X → Fin size
  center : Fin size → X
  sec (i) : cell (center i) = i
  clopen (i) : IsClopen {x | cell x = i}
  equiv (x y) : cell x = cell y ↔ code S W n x = code S W n y

theorem partition_exists {S : Set X} {W : X → Fin s → ℤ_[p]}
    (cl : IsClopen S) (cw : Continuous W) (n : ℕ) : Nonempty (Partition S W n) :=
  let f := code S W n
  let e := Fintype.equivFin (Set.range f)
  let a := fun x => e (Set.rangeFactorization f x)
  let b := fun i => (e.symm i).property.choose
  have t (i) : a (b i) = i :=
    (congrArg e (show Set.rangeFactorization f (b i) = e.symm i from
      Subtype.ext (e.symm i).property.choose_spec)).trans (e.apply_symm_apply i)
  have bin : Continuous fun x => decide (x ∈ S) :=
    continuous_iff_continuousAt.mpr fun x => by
      rw [ContinuousAt, nhds_discrete Bool, tendsto_pure]
      by_cases h : x ∈ S
      · filter_upwards [cl.2.mem_nhds h] with y hy
        simp [h,hy]
      · filter_upwards [cl.1.isOpen_compl.mem_nhds (Set.mem_compl h)] with y hy
        simp [h,show y ∉ S from hy]
  have c : Continuous f := bin.prodMk (continuous_pi fun j =>
    (continuous_reduction _).comp ((continuous_apply j).comp cw))
  have ca : Continuous a :=
    (continuous_of_discreteTopology (f := e)).comp (c.subtype_mk _)
  ⟨⟨_,a,b,t,fun i => (isClopen_discrete ({i} : Set _)).preimage ca,fun _ _ =>
    e.injective.eq_iff.trans Subtype.ext_iff⟩⟩

namespace Partition
variable {S : Set X} {W : X → Fin s → ℤ_[p]} {n : ℕ} (A : Partition S W n)

def rows := W ∘ A.center

theorem side (x : X) : x ∈ S ↔ A.center (A.cell x) ∈ S :=
  have t := congrArg Prod.fst ((A.equiv _ _).mp (A.sec (A.cell x)).symm)
  by simpa [code] using t

theorem reduction (x : X) :
    PadicInt.toZModPow (n+1) ∘ W x = PadicInt.toZModPow (n+1) ∘ A.rows (A.cell x) :=
  congrArg Prod.snd ((A.equiv _ _).mp (A.sec (A.cell x)).symm)

theorem close (x : X) (j : Fin s) :
    (p : ℤ_[p]) * p^n ∣ W x j - A.rows (A.cell x) j :=
  by
    rw [← pow_succ', ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrFun (A.reduction x) j

theorem congruent (x : X) (v : Fin s → ℤ_[p]) :
    PadicInt.toZModPow n (W x ⬝ᵥ v) =
      PadicInt.toZModPow n (A.rows (A.cell x) ⬝ᵥ v) :=
  have t : PadicInt.toZModPow (n+1) (W x ⬝ᵥ v) =
      PadicInt.toZModPow (n+1) (A.rows (A.cell x) ⬝ᵥ v) :=
    by rw [RingHom.map_dotProduct, RingHom.map_dotProduct, A.reduction]
  by rw [← PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.le_succ n),
    RingHom.comp_apply, RingHom.comp_apply,t]

end Partition
end OrdinaryGeometry.Frames
end
end

/- HeavyCells -/
section
open Module Finset
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Frames

variable {A R : Type} [Fintype A] [CommRing R] {s : ℕ} (W : A → Fin s → R) (d : R)

theorem detects_heavy (m : A → ℝ) (pos : ∀ i, 0 ≤ m i) {ρ B : ℝ} (pr : 0 ≤ ρ)
    (anti : ∀ v : Fin s → R, (∃ i, v i = 1) →
      ∑ i, (if d ∣ W i ⬝ᵥ v then m i else 0) ≤ B)
    (mass : B + Fintype.card A * ρ < ∑ i, m i) :
    Detects (fun i : {i // ρ ≤ m i} => W i.val) d :=
  fun v hv => Classical.byContradiction fun no =>
    have le (i : A) (_ : i ∈ univ) :
        m i ≤ (if d ∣ W i ⬝ᵥ v then m i else 0) + ρ :=
      if h : ρ ≤ m i then
        have dvd : d ∣ W i ⬝ᵥ v := Classical.byContradiction fun t => no ⟨⟨i,h⟩,t⟩
        by rw [ite_eq_left dvd]; exact le_add_of_nonneg_right pr
      else
        (le_of_not_ge h).trans (le_add_of_nonneg_left (ite_nonneg (pos i) le_rfl))
    have sum := Finset.sum_le_sum le
    by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at sum
      exact mass.not_ge (sum.trans (add_le_add (anti v hv) le_rfl))

theorem pick_heavy [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R] (hd : d ≠ 0)
    (m : A → ℝ) (pos : ∀ i, 0 ≤ m i) {ρ B : ℝ} (pr : 0 ≤ ρ)
    (anti : ∀ v : Fin s → R, (∃ i, v i = 1) →
      ∑ i, (if d ∣ W i ⬝ᵥ v then m i else 0) ≤ B)
    (mass : B + Fintype.card A * ρ < ∑ i, m i) :
    ∃ a : Fin s → A, Pick W d a ∧ ∀ i, ρ ≤ m (a i) :=
  let v : {i // ρ ≤ m i} → Fin s → R := fun i => W i.val
  let ⟨a,t⟩ := pick_basis v d hd (detects_heavy W d m pos pr anti mass)
  ⟨Subtype.val ∘ a,⟨Subtype.val_injective.comp t.inj,t.independent,t.covers⟩,fun i => (a i).property⟩

omit [Fintype A] in
theorem Pick.hit {a : Fin s → A} (h : Pick W d a)
    {v : Fin s → R} (ne : ∃ j, d * v j ≠ 0) :
    ∃ i, W (a i) ⬝ᵥ v ≠ 0 :=
  let ⟨j,hj⟩ := ne
  let ⟨t,eqWitness⟩ := h.covers (Pi.single j 1)
  Classical.byContradiction fun no =>
    have zero (i) : W (a i) ⬝ᵥ v = 0 := Classical.byContradiction fun n => no ⟨i,n⟩
    have ev := congrArg (· ⬝ᵥ v) eqWitness
    hj (by simpa only [smul_dotProduct, single_dotProduct, one_mul, sum_dotProduct, zero,
      mul_zero, sum_const_zero, smul_eq_mul] using ev)

end OrdinaryGeometry.Frames
end
end

/- RobustPick -/
section
open Finset
open scoped Classical
noncomputable section
namespace OrdinaryGeometry.Frames

variable {A R : Type} [Fintype A] [CommRing R] {s : ℕ} (W : A → Fin s → R) (d : R)

def cost (w : A → ℝ) (v : Fin s → R) :=
  ∑ i, if d ∣ W i ⬝ᵥ v then w i else 0

def tolerance (A : Type) [Fintype A] (δ : ℝ) := δ / (4 * ((Fintype.card A : ℝ)+1))

theorem tolerance_pos {δ : ℝ} (h : 0 < δ) : 0 < tolerance A δ :=
  by unfold tolerance; positivity

theorem tolerance_sum {δ : ℝ} (h : 0 < δ) :
    Fintype.card A * tolerance A δ ≤ δ/4 :=
  have t := tolerance_pos (A := A) h
  calc
    _ ≤ ((Fintype.card A : ℝ)+1) * tolerance A δ :=
      mul_le_mul_of_nonneg_right (by simp) t.le
    _ = _ := by unfold tolerance; field_simp

theorem cost_upper {m m' w : A → ℝ} {e : ℝ} (v : Fin s → R)
    (dom : ∀ i, m i ≤ m' i) (err : ∑ i, |m' i - w i| ≤ e) :
    cost W d m v ≤ cost W d w v + e :=
  have t (i : A) (_ : i ∈ univ) :
      (if d ∣ W i ⬝ᵥ v then m i else 0) ≤
        (if d ∣ W i ⬝ᵥ v then w i else 0) + |m' i - w i| :=
    by split <;> linarith [dom i,le_abs_self (m' i - w i),abs_nonneg (m' i - w i)]
  have l := sum_le_sum t
  by rw [sum_add_distrib] at l; exact l.trans (add_le_add le_rfl err)

theorem robust_pick [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]
    (hd : d ≠ 0) {δ base : ℝ} (hδ : 0 < δ) {m m' w : A → ℝ}
    (anti : ∀ v : Fin s → R, (∃ i, v i = 1) → cost W d w v ≤ base + δ/4)
    (dom : ∀ i, m i ≤ m' i) (nonneg : ∀ i, 0 ≤ m i)
    (err : ∑ i, |m' i - w i| ≤ δ/4) (mass : base + δ ≤ ∑ i, m i) :
    ∃ a : Fin s → A, Pick W d a ∧ ∀ i, tolerance A δ ≤ m (a i) :=
  pick_heavy W d hd m nonneg (tolerance_pos hδ).le
    (B := base + δ/4 + δ/4)
    (fun v hv => (cost_upper W d v dom err).trans (add_le_add (anti v hv) le_rfl))
    (by linarith [tolerance_sum (A := A) hδ])

end OrdinaryGeometry.Frames
end
end

/- FrameLimit -/
section
open MeasureTheory Filter Set
open scoped ENNReal Classical
noncomputable section
namespace OrdinaryGeometry.Frames

open OrdinaryGeometry.Vanishing

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set X} {W : X → Fin s → ℤ_[p]}

namespace Partition

variable (A : Partition S W n) (μ : Measure X) [IsFiniteMeasure μ]

def mass (i : Fin A.size) := μ.real (A.cell ⁻¹' {i})

theorem cost_eq (v : Fin s → ℤ_[p]) :
    cost A.rows ((p : ℤ_[p])^n) (A.mass μ) v = μ.real (small Set.univ W v n) :=
  let T := Finset.univ.filter fun i => (p : ℤ_[p])^n ∣ A.rows i ⬝ᵥ v
  have eqWitness : A.cell ⁻¹' (T : Set (Fin A.size)) = small Set.univ W v n :=
    Set.ext fun x => by
      simp only [mem_preimage, Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and,
        small, Set.mem_ofPred, mem_univ, A.congruent x v]
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have sum := sum_measureReal_preimage_singleton (μ := μ) T (f := A.cell)
    (fun i _ => (A.clopen i).2.measurableSet)
  by
    rw [eqWitness] at sum
    simpa only [T, Finset.sum_filter, cost, mass] using sum

end Partition

theorem partition_limit (μ : Measure X) [IsFiniteMeasure μ]
    (hs : IsClopen S) (cw : Continuous W)
    (h : ∀ v : Fin s → ℤ_[p], v ≠ 0 → μ {x | W x ⬝ᵥ v = 0} ≤ μ Sᶜ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (A : Partition S W n), ∀ v : Fin s → ℤ_[p], (∃ i, v i = 1) →
      cost A.rows ((p : ℤ_[p])^n) (A.mass μ) v ≤ μ.real Sᶜ + δ/4 :=
  let ε := μ.real Sᶜ + δ/4
  have pos : μ Sᶜ < ENNReal.ofReal ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr
      (show μ.real Sᶜ < μ.real Sᶜ + δ/4 from lt_add_of_pos_right _ (by positivity))
  have hz (v : Fin s → ℤ_[p]) (hv : ∃ i, v i = 1) :
      μ {x | x ∈ Set.univ ∧ W x ⬝ᵥ v = 0} < ENNReal.ofReal ε :=
    let ⟨i,hi⟩ := hv
    have ne : v ≠ 0 := fun eqWitness => zero_ne_one ((congrFun eqWitness i).symm.trans hi)
    (measure_mono (fun _ hx => hx.2)).trans_lt ((h v ne).trans_lt pos)
  let ⟨n,t⟩ := (uniform_upper μ MeasurableSet.univ cw normalized_compact hz).exists
  let ⟨A⟩ := partition_exists hs cw n
  ⟨n,A,fun v hv => (A.cost_eq μ v).trans_le
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp (t v hv)).le⟩

end OrdinaryGeometry.Frames
end
end

/- Angular -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {Y : Flow} (γ : Y →ₜ* GalQ)

def strip (Y : Flow) (r t : ℝ) : Set Y := {z | |Y.pos z - t| < r}

theorem strip_volume (r t : ℝ) : volume (strip Y r t) = ENNReal.ofReal (2*r) :=
  have eqWitness : strip Y r t = Y.pos ⁻¹' Ioo (t-r) (t+r) := by
    ext z
    rw [strip, mem_ofPred, abs_lt, mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  by rw [eqWitness,Y.volume_preimage_pos measurableSet_Ioo,Real.volume_Ioo]; ring_nf

theorem strip_open (r t : ℝ) : IsOpen (strip Y r t) :=
  isOpen_lt (Y.continuous_pos.sub continuous_const).abs continuous_const

def angular (r : ℝ) : Measure GalQ :=
  (volume.restrict (strip Y r 0)).map γ

theorem angular_apply (r : ℝ) {S : Set GalQ} (meas : MeasurableSet S) :
    angular γ r S = volume (γ ⁻¹' S ∩ strip Y r 0) := by
  rw [angular, Measure.map_apply (show Measurable γ from γ.continuous.measurable) meas,
    Measure.restrict_apply (meas.preimage (show Measurable γ from γ.continuous.measurable))]

instance angular_finite (r : ℝ) : IsFiniteMeasure (angular γ r) :=
  ⟨by
      rw [angular_apply γ r MeasurableSet.univ, preimage_univ, univ_inter, strip_volume]
      exact ENNReal.ofReal_lt_top⟩

theorem translate_angular (r t : ℝ) {S : Set GalQ} (meas : MeasurableSet S) :
    volume (γ ⁻¹' S ∩ strip Y r t) = angular γ r S :=
  by
    rw [angular_apply γ r meas, ← measure_preimage_mul _ (Y.real t)]
    simp [strip,preimage]; rfl

theorem angular_left (surj : Function.Surjective γ) (r : ℝ) :
    IsMulLeftInvariant (angular γ r) :=
  (forall_measure_preimage_mul_iff _).mp fun g S hs =>
    let ⟨u,e⟩ := surj g
    have t : γ (Y.phase u) = g := by simp [Y.phase_apply, e]
    by
      rw [angular_apply γ r (hs.preimage (show Measurable (fun x : GalQ => g*x) by fun_prop)),
        angular_apply γ r hs]
      conv_rhs => rw [← measure_preimage_mul _ (Y.phase u)]
      simp [strip,preimage,t]; rfl

theorem angular_right (surj : Function.Surjective γ) (r : ℝ) :
    IsMulRightInvariant (angular γ r) :=
  (forall_measure_preimage_mul_right_iff _).mp fun g S hs =>
    let ⟨u,e⟩ := surj g
    have t : γ (Y.phase u) = g := by simp [Y.phase_apply, e]
    by
      rw [angular_apply γ r (hs.preimage (show Measurable (fun x : GalQ => x*g) by fun_prop)),
        angular_apply γ r hs]
      conv_rhs => rw [← measure_preimage_mul_right _ (Y.phase u)]
      simp [strip,preimage,t]; rfl

end OrdinaryGeometry.Cosets
end
end

/- RegularSystem -/
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.Motives
open Matrix Module Filter NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.WeilData OrdinaryGeometry.Translates MeasureTheory MeasureTheory.Measure
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def rowMap (M : Coefs 101) : GalQ → Fin M.s → ℤ_[101] := (adjusted M).form 0

theorem rowMap_continuous (M : Coefs 101) : Continuous (rowMap M) :=
  continuous_const.matrix_vecMul (adjusted M).act.continuous

structure RegularSystem (H : Subgroup GalQ) (M : Coefs 101) : Prop where
  cl : IsClopen (H : Set GalQ)
  nonzero : M.f ≠ 0
  zero (μ : Measure GalQ) [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ]
      [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      (v : Fin M.s → ℤ_[101]) : v ≠ 0 →
    μ {x | rowMap M x ⬝ᵥ v = 0} ≤ μ (H : Set GalQ)ᶜ
  off {σ τ} : σ ∉ H → τ ∈ H → entry (adjusted M) σ τ = 0

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
variable {D : Lattice.Data B g} {Z : Labels F g} {h r : ℕ}
    (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin r) ℤ_[101] (lattice (kernelFunction D h)))

theorem system_rows (σ : GalQ) :
    rowMap (system tr hh b) σ = scalar σ • row b σ :=
  have t : (system tr hh b).form 0 σ = row b σ :=
    (row_translate b 1 σ).trans (congrArg (row b) (one_mul σ))
  (adjusted_form (system tr hh b) 0 σ).trans (congrArg (scalar σ • ·) t)

theorem system_nonzero : (system tr hh b).f ≠ 0 :=
  have ne : kernelFunction D h 1 ≠ 0 :=
    (show kernelFunction D h 1 = exteriorValue h (representation D 1) from
      character_on (representation D) h 1).trans_ne (exterior_nonzero (representation D) hh)
  fun e => ne ((form_value tr hh b 1 0).symm.trans (by rw [e, dotProduct_zero]))

theorem regular_system (c : Lattice.TorsionCount B g)
    (hc : (D.coordinates c).PolynomialContinuation Set.univ) :
    RegularSystem (subgroup F) (system tr hh b) :=
  have hu : uniqueOpen (fun a => exteriorValue h (representation D a)) :=
    realized_unique D c hc h
  ⟨clopen F,system_nonzero tr hh b,
    fun μ _ _ _ _ (v : Fin r → ℤ_[101]) ne =>
      have t := zero_bound μ (clopen F).1 (kernel_cont D h) hu b v ne
      (measure_mono (fun x hx =>
        have e : rowMap (system tr hh b) x ⬝ᵥ v = 0 := hx
        have u : (scalar x) * (row b x ⬝ᵥ v) = 0 :=
          (smul_dotProduct (scalar x) (row b x) v).symm.trans
            ((congrArg (fun u : Fin r → ℤ_[101] => u ⬝ᵥ v) (system_rows tr hh b x).symm).trans e)
        (mul_eq_zero.mp u).resolve_left (scalar_ne_zero x))).trans t,
    fun {_ _} ho ht => off_block tr hh b ho ht⟩

end OrdinaryGeometry.Cosets
end
end

/- FrameStairs -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set Matrix Function
noncomputable section
namespace OrdinaryGeometry.Frames.Partition

variable {X : Type} [TopologicalSpace X] {s p : ℕ} [Fact p.Prime] {n : ℕ}
    {S : Set X} {W : X → Fin s → ℤ_[p]} (A : Partition S W n)

abbrev choices := {a : Fin s → Fin A.size // Pick A.rows ((p : ℤ_[p])^n) a}



variable {L : Lin} [World L] {R : Digits L p} (c : Lead R)

def fits (a : A.choices) (N m : ℕ) : Prop :=
  ∃ (ρ : L.SubspaceFlag) (y : Fin s → L.SubspaceFlag),
    IsOrthogonalStaircase ρ y ∧
      ∀ i, ∀ x : X, A.cell x = a.val i →
        d2 (ρ + c.mark N m (W x) 0) (ρ + y i) ≤ c.C / Real.sqrt N

theorem fits_one (a : A.choices) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 10*N ≤ m → A.fits c a N m :=
  let ⟨d,h⟩ := c.exists_stair a.property.independent
  (eventually_gt_atTop d).mono fun N big m large =>
    let ⟨ρ,y,orth,est⟩ := h N (by omega) m (by omega) ∅
    have t (i) (x : X) (hx : A.cell x = a.val i) :
        d2 (ρ + c.mark N m (W x) 0) (ρ + y i) ≤ c.C / Real.sqrt N :=
      let ⟨e,he⟩ := a.property.perturb A.rows ((p : ℤ_[p])^n) p i (W x)
        (fun j => by rw [← hx]; exact A.close x j)
      by
        rw [he]
        exact est i e 0 (fun _ _ _ => rfl)
    ⟨ρ,y,orth,t⟩

theorem fits_all :
    ∀ᶠ N : ℕ in atTop, ∀ a : A.choices, ∀ m : ℕ, 10*N ≤ m → A.fits c a N m :=
  Filter.eventually_all.mpr fun a => A.fits_one c a

end OrdinaryGeometry.Frames.Partition
end
end

/- FrameEventual -/
section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OrdinaryGeometry.Frames

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {s p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set X} {W : X → Fin s → ℤ_[p]}

namespace Partition

def Adequate (A : Partition S W n) (μ : Measure X) (δ : ℝ) : Prop :=
  ∀ v : Fin s → ℤ_[p], (∃ i, v i = 1) →
    cost A.rows ((p : ℤ_[p])^n) (A.mass μ) v ≤ μ.real Sᶜ + δ/4

variable {A : Partition S W n} {μ : Measure X} {δ : ℝ}

theorem Adequate.eventual {I : Type} {l : Filter I} {w : I → Fin A.size → ℝ}
    (h : A.Adequate μ δ) (hd : 0 < δ)
    (conv : ∀ i, Tendsto (fun z => w z i) l (𝓝 (A.mass μ i))) :
    ∀ᶠ z in l, ∀ m : Fin A.size → ℝ, (∀ i, 0 ≤ m i) → (∀ i, m i ≤ w z i) →
      μ.real Sᶜ + δ ≤ ∑ i, m i →
      ∃ a : Fin s → Fin A.size, Pick A.rows ((p : ℤ_[p])^n) a ∧
        ∀ i, tolerance (Fin A.size) δ ≤ m (a i) :=
  have t : Tendsto (fun z => ∑ i, |w z i - A.mass μ i|) l (𝓝 0) :=
    have one (i) : Tendsto (fun z => |w z i - A.mass μ i|) l (𝓝 0) := by
      simpa using ((conv i).sub_const (A.mass μ i)).abs
    by simpa using tendsto_finsetSum Finset.univ (fun i _ => one i)
  have nz : (p : ℤ_[p])^n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  (t.eventually_lt_const (show 0 < δ/4 by positivity)).mono fun _ hz _ pos dom mass =>
    robust_pick _ _ nz hd h dom pos hz.le mass

end Partition
end OrdinaryGeometry.Frames
end
end

/- SystemFrames -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open OrdinaryGeometry.Frames
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Y : Flow} {γ : Y →ₜ* GalQ} {H : Subgroup GalQ} {M : Coefs 101}

theorem angular_regular (r : ℝ) :
    InnerRegularCompactLTTop (angular γ r) :=
  InnerRegularCompactLTTop.map_of_continuous (show Continuous γ from γ.continuous)

theorem angular_pos (surj : Function.Surjective γ) {r : ℝ} (hr : 0 < r)
    {U : Set GalQ} (op : IsOpen U) (ne : U.Nonempty) :
    0 < (angular γ r).real U :=
  let ⟨g,hg⟩ := ne
  let ⟨z,e⟩ := surj g
  have t : γ (Y.phase z) = g := by simp [Y.phase_apply, e]
  have pos : 0 < angular γ r U :=
    (angular_apply γ r op.measurableSet).symm ▸
      ((op.preimage (show Continuous γ from γ.continuous)).inter
        (strip_open r 0)).measure_pos volume
        ⟨Y.phase z,show γ (Y.phase z) ∈ U from t.symm ▸ hg,
          by simpa [strip] using hr⟩
  ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)

theorem RegularSystem.catalog (h : RegularSystem H M)
    (surj : Function.Surjective γ) (r : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (A : Partition (H : Set GalQ) (rowMap M) n),
      A.Adequate (angular γ r) δ :=
  letI := angular_left γ surj r
  letI := angular_right γ surj r
  letI := angular_regular (γ := γ) r
  partition_limit _ h.cl (rowMap_continuous M) (h.zero _) hd

theorem RegularSystem.hit (h : RegularSystem H M) {n : ℕ}
    (A : Partition (H : Set GalQ) (rowMap M) n)
    (a : Fin M.s → Fin A.size) (pick : Pick A.rows ((101 : ℤ_[101])^n) a) :
    ∃ i, A.center (a i) ∈ H :=
  let ⟨j,hj⟩ := Function.ne_iff.mp h.nonzero
  have t : ∃ j, (101 : ℤ_[101])^n * M.f j ≠ 0 :=
    ⟨j,mul_ne_zero (pow_ne_zero n (by norm_num)) hj⟩
  let ⟨i,hi⟩ := pick.hit A.rows ((101 : ℤ_[101])^n) t
  ⟨i,Classical.byContradiction fun ho =>
    have u := h.off ho H.one_mem
    have e : (adjusted M).act 1 *ᵥ (adjusted M).f = M.f := by
      rw [map_one,one_mulVec]; rfl
    hi (by rw [entry, e] at u; exact u)⟩

end OrdinaryGeometry.Cosets
end
end

/- GateMotion -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Matrix Filter
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {L : Lin} [World L] {R : Digits L 101} (c : Lead R)
    {N n : ℕ} (M : Coefs 101)

def shiftColumn (τ : GalQ) (m : Controls 101 → ℕ) (u : Controls 101) :
    Fin M.s → ℤ_[101] := m u • (M.act τ *ᵥ M.f)

theorem shift_read (σ τ : GalQ) (m : Controls 101 → ℕ) (u : Controls 101) :
    M.form 0 σ ⬝ᵥ shiftColumn M τ m u = m u • entry M σ τ :=
  dotProduct_smul _ _ _

theorem shift_finite (τ : GalQ) {m : Controls 101 → ℕ} (hm : Finitary m) :
    Finitary (shiftColumn M τ m) :=
  hm.map fun i => i • (M.act τ *ᵥ M.f)

def sizeError (N : ℕ) := (2 * c.C + 4) / Real.sqrt N

theorem gate_bound (σ τ : GalQ) (hn : 0 < N) (slack : N + M.slack ≤ n)
    {m : Controls 101 → ℕ} (hm : Finitary m)
    {δ : Controls 101 → UnitAddCircle} (hd : Finitary δ)
    (bound : ∀ u, dist (fracPow n (m u • entry M σ τ)) (δ u) ≤ ((101 : ℝ)^N)⁻¹) :
    d2 (R.gate (push 0 n (shiftColumn M τ m)) • c.mark N n (M.form 0 σ) 0)
      (c.mark N n (M.form 0 σ) δ) ≤ sizeError c N :=
  have t := c.d2_mark_le_of_rare (M.ample hn slack 0 σ)
    (hm.map fun i => fracPow n (i • entry M σ τ)) hd
    (E := ∅) (ε := 0) (by simp) (fun u _ => by simpa only [Nat.cast_ofNat] using bound u)
  by
    rw [c.push_mark (shift_finite M τ hm)]
    simpa only [Pi.zero_apply, zero_add, shift_read, Real.sqrt_zero, mul_zero, sizeError] using t

theorem lift_phase {p k : ℕ} (σ τ : GalQ) (hn : 0 < N) (slack : N + M.slack ≤ n)
    (cover : ∀ x : UnitAddCircle, ∃ i : ℕ, i < p^k ∧
      dist (fracPow n (i • entry M σ τ)) x ≤ ((101 : ℝ)^N)⁻¹)
    {δ : Controls 101 → UnitAddCircle} (hd : Finitary δ) :
    ∃ m : Controls 101 → ℕ, Finitary m ∧ (∀ u, m u < p^k) ∧
      d2 (R.gate (push 0 n (shiftColumn M τ m)) • c.mark N n (M.form 0 σ) 0)
        (c.mark N n (M.form 0 σ) δ) ≤ sizeError c N :=
  let f (x) := (cover x).choose
  have hm := hd.map f
  ⟨_,hm,fun u => (cover (δ u)).choose_spec.1,
    gate_bound c M σ τ hn slack hm hd (fun u => (cover (δ u)).choose_spec.2)⟩

end OrdinaryGeometry.Cosets
end
end

/- HiddenChild -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Matrix Filter Set BesselInequality
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {R : Digits L 101} (c : Lead R) {N n : ℕ} (M : Coefs 101)

theorem hidden_offset (v : L.Place) {C : ℝ} {P : L.SubspaceFlag} (norm : ‖P‖ ≤ C)
    (ignore : ∀ a, Ignores R univ (response v a P))
    (σ : GalQ) (hn : 0 < N) (hs : N + M.slack ≤ n) :
    ∃ δ : Controls 101 → UnitAddCircle, Finitary δ ∧
      ∀ a, response v a P (c.mark N n (M.form 0 σ) δ) ≤ C * slack c N 0 :=
  let ⟨K,e⟩ := Control.exists_digits (ℓ := 101) (Finset.range N)
  have s := scrambles_offset K (show N ≤ K.digits.card by simp [e]) (le_refl (0 : ℝ))
  have va := (M.ample hn hs 0 σ).variesOn (r := 0) le_rfl (k := fun _ => ()) (fun _ _ _ => rfl)
  ⟨_,s.finitary,fun a => by
    simpa using hides_mark c (δ := 0) (isPairing_response v a norm)
      (ignore a) infinite_univ va.isVariable (.const _) (fun _ _ _ => rfl)
      (dependsOn_univ _) s⟩

theorem hidden_child (v : L.Place) {C E B a : ℝ} {Y P : L.SubspaceFlag}
    (hC : 0 ≤ C) (norm : ‖P‖ ≤ C)
    (ignore : ∀ t, Ignores R univ (response v t P))
    {p k : ℕ} (σ τ : GalQ) (hn : 0 < N) (hs : N + M.slack ≤ n)
    (cover : ∀ x : UnitAddCircle, ∃ i : ℕ, i < p^k ∧
      dist (fracPow n (i • entry M σ τ)) x ≤ ((101 : ℝ)^N)⁻¹)
    (move : ∀ m : Controls 101 → ℕ, Finitary m → (∀ u, m u < p^k) →
      d2 (R.gate (push 0 n (shiftColumn M τ m)) • P) P ≤ E)
    (ha : 0 < a) (hB : 0 < B) :
    response v a (c.mark N n (M.form 0 σ) 0) Y ≤
      C * (slack c N 0 + sizeError c N) + E + rampDist v B Y P :=
  let y := c.mark N n (M.form 0 σ) 0
  have hy : ‖y‖ ≤ 1 := c.norm_mark_le ..
  let ⟨δ,f,hidden⟩ := hidden_offset c M v norm ignore σ hn hs
  let ⟨m,hm,lt,small⟩ := lift_phase c M σ τ hn hs cover f
  let u := R.gate (push 0 n (shiftColumn M τ m))
  OrdinaryReduction.hidden_exchange v ha hB y Y P hy fun t _ =>
    have h₁ := response_le_moved v t u P y
    have h₂ := (le_of_abs_le (abs_rampPairing_sub_right v t P (u • y)
      (c.mark N n (M.form 0 σ) δ))).trans
        ((mul_le_mul_of_nonneg_right norm (d2_nonneg ..)).trans
          (mul_le_mul_of_nonneg_left small hC))
    have h₃ := (mul_le_of_le_one_right (rampDist_nonneg v t (u • P) P) hy).trans
      ((rampDist_le_l2Dist ..).trans (move m hm lt))
    by linarith [hidden t]

end OrdinaryGeometry.Cosets
end
end

/- Step -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

structure Step (γ : Z →ₜ* GalQ) (M : Coefs 101) (f : Z → ℝ) : Prop where
  bound : BddReal f
  pos : ∀ z, 0 ≤ f z
  support : ∀ z, f z ≠ 0 → |Z.pos z| ≤ 1
  cont : ∀ᵐ z, ContinuousAt f z
  edges : ∃ J : Finset ℝ, ∀ᶠ n : ℕ in atTop, ∀ z u : Z, γ u ∈ (adjusted M).level n →
    (∀ a ∈ J, |Z.pos u| < |Z.pos z - a|) → f (z*u) = f z

namespace Step

theorem confined (h : Step γ M f) : Confined f :=
  ⟨h.bound,1,h.support⟩

theorem zero : Step γ M 0 :=
  ⟨BddReal.const 0,fun _ => le_rfl,fun _ h => (h rfl).elim,
    .of_forall fun _ => continuousAt_const,∅,.of_forall fun _ _ _ _ _ => rfl⟩

theorem add (h : Step γ M f) (k : Step γ M g) : Step γ M (f+g) :=
  let ⟨J,t⟩ := h.edges
  let ⟨K,s⟩ := k.edges
  ⟨h.bound.add k.bound,fun z => add_nonneg (h.pos z) (k.pos z),
    fun z hz => by
      by_cases d : f z = 0
      · exact k.support z (by simpa only [Pi.add_apply, d, zero_add] using hz)
      · exact h.support z d,
    (h.cont.and k.cont).mono fun _ e => e.1.add e.2,
    J ∪ K, (t.and s).mono fun _ hn z u hu ha =>
      congrArg₂ (·+·) (hn.1 z u hu fun a e => ha a (Finset.mem_union.mpr (.inl e)))
        (hn.2 z u hu fun a e => ha a (Finset.mem_union.mpr (.inr e)))⟩

theorem sum {ι : Type} (s : Finset ι) {x : ι → Z → ℝ}
    (h : ∀ i ∈ s, Step γ M (x i)) : Step γ M (∑ i ∈ s, x i) :=
  Finset.sum_induction x (Step γ M) (fun _ _ => Step.add) Step.zero h

def style (h : Step γ M f) (B : Coefs 101) : Style B Z :=
  ⟨f,fun _ => 0,0,
    ⟨h.bound.measurable,h.pos,
      let ⟨C,c⟩ := h.bound.bounded
      ⟨max C 1, fun z => ⟨(le_of_abs_le (c z)).trans (le_max_left ..),
        fun nz => (h.support z nz).trans (le_max_right ..)⟩⟩,
       fun _ => measurable_const,∅,fun _ _ _ _ => rfl⟩,
    measurable_const⟩

theorem fits (h : Step γ M f) (B : Coefs 101) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (h.style B).Fits C n :=
  let ⟨K,hK⟩ := h.bound.bounded
  let I : Finset ℝ := {-1,0,1}
  ⟨max K 4, lt_max_of_lt_right (by norm_num), fun n hn =>
    ⟨fun z => (le_of_abs_le (hK z)).trans (le_max_left ..),
     fun {z} nz => (h.support z nz).trans
       (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)),
     I, le_trans (b := (4 : ℝ)) (by norm_num [I]) (le_max_right ..),
     fun z nz => by
       have t := abs_le.mp (h.support z nz)
       simp only [I, Finset.mem_insert, Finset.mem_singleton, unitBand, mem_preimage, mem_Ico]
       by_cases h₁ : Z.pos z < 0
       · exact ⟨-1,.inl rfl,t.1,by linarith⟩
       · by_cases h₂ : Z.pos z < 1
         · exact ⟨0,.inr (.inl rfl),le_of_not_gt h₁,by linarith⟩
         · exact ⟨1,.inr (.inr rfl),le_of_not_gt h₂,by linarith⟩⟩⟩

end Step
end OrdinaryGeometry.Cosets
end
end

/- StableSet -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

structure StableSet (γ : Z →ₜ* GalQ) (M : Coefs 101) (A : Set Z) : Prop where
  meas : MeasurableSet A
  steady : ∀ᵐ z, ∀ᶠ z' in 𝓝 z, z' ∈ A ↔ z ∈ A
  edges : ∃ J : Finset ℝ, ∀ᶠ n : ℕ in atTop, ∀ z u : Z, γ u ∈ (adjusted M).level n →
    (∀ a ∈ J, |Z.pos u| < |Z.pos z - a|) → (z*u ∈ A ↔ z ∈ A)

namespace StableSet

variable {A B : Set Z}

theorem inter (h : StableSet γ M A) (k : StableSet γ M B) :
    StableSet γ M (A ∩ B) :=
  let ⟨J,t⟩ := h.edges
  let ⟨K,s⟩ := k.edges
  ⟨h.meas.inter k.meas,
    (h.steady.and k.steady).mono fun _ e =>
      (e.1.and e.2).mono fun _ p => and_congr p.1 p.2,
    J ∪ K, (t.and s).mono fun _ hn z u hu ha =>
      and_congr (hn.1 z u hu fun a e => ha a (Finset.mem_union.mpr (.inl e)))
        (hn.2 z u hu fun a e => ha a (Finset.mem_union.mpr (.inr e)))⟩

theorem compl (h : StableSet γ M A) : StableSet γ M Aᶜ :=
  let ⟨J,t⟩ := h.edges
  ⟨h.meas.compl, h.steady.mono fun _ e => e.mono fun _ p => not_congr p,
    J,t.mono fun _ e z u hu ha => not_congr (e z u hu ha)⟩

theorem cut_aux (k : StableSet γ M A) (b : BddReal f) (p : ∀ z, 0 ≤ f z)
    (supp : ∀ z ∈ A, f z ≠ 0 → |Z.pos z| ≤ 1) (c : ∀ᵐ z, ContinuousAt f z)
    (t : ∃ J : Finset ℝ, ∀ᶠ n : ℕ in atTop, ∀ z u : Z, γ u ∈ (adjusted M).level n →
      (∀ a ∈ J, |Z.pos u| < |Z.pos z - a|) → f (z*u) = f z) :
    Step γ M (A.indicator f) :=
  let ⟨J,h⟩ := t
  let ⟨K,s⟩ := k.edges
  ⟨b.indicator k.meas,indicator_nonneg (fun z _ => p z),
    fun z hz => by
      by_cases a : z ∈ A
      · exact supp z a (by simpa [a] using hz)
      · exact (hz (indicator_of_notMem a f)).elim,
    (c.and k.steady).mono fun z e => by
      by_cases a : z ∈ A
      · exact e.1.congr (e.2.mono fun _ w => (indicator_of_mem (w.mpr a) f).symm)
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          (e.2.mono fun _ w => (indicator_of_notMem (mt w.mp a) f).symm),
    J ∪ K, (h.and s).mono fun _ hn z u hu ha => by
      have fz := hn.1 z u hu fun a e => ha a (Finset.mem_union.mpr (.inl e))
      have az := hn.2 z u hu fun a e => ha a (Finset.mem_union.mpr (.inr e))
      by_cases a : z ∈ A
      · rw [indicator_of_mem (az.mpr a),indicator_of_mem a,fz]
      · rw [indicator_of_notMem (mt az.mp a),indicator_of_notMem a]⟩

theorem cut (k : StableSet γ M A) (h : Step γ M f) : Step γ M (A.indicator f) :=
  k.cut_aux h.bound h.pos (fun z _ => h.support z) h.cont h.edges

theorem constant (k : StableSet γ M A) {r : ℝ} (p : 0 ≤ r)
    (supp : ∀ z ∈ A, |Z.pos z| ≤ 1) : Step γ M (A.indicator fun _ => r) :=
  k.cut_aux (BddReal.const r) (fun _ => p) (fun z hz _ => supp z hz)
    (.of_forall fun _ => continuousAt_const) ⟨∅, .of_forall fun _ _ _ _ _ => rfl⟩

end StableSet
end OrdinaryGeometry.Cosets
end
end

/- BoxSegments -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

def box (γ : Z →ₜ* GalQ) (S : Set GalQ) (a b : ℝ) : Set Z :=
  γ ⁻¹' S ∩ Z.pos ⁻¹' Ico a b

theorem box_meas {S : Set GalQ} (hs : MeasurableSet S) (a b : ℝ) :
    MeasurableSet (box γ S a b) :=
  (hs.preimage (show Measurable γ from γ.continuous.measurable)).inter
    (measurableSet_Ico.preimage Z.continuous_pos.measurable)

theorem ae_edge (Z : Flow) (a : ℝ) : ∀ᵐ z, Z.pos z ≠ a :=
  by
    rw [ae_iff]
    have eqWitness : {z : Z | ¬ Z.pos z ≠ a} = Z.pos ⁻¹' {a} := by ext; simp
    rw [eqWitness,Z.volume_preimage_pos (measurableSet_singleton a)]
    exact measure_singleton _

theorem box_mass {S : Set GalQ} (hs : MeasurableSet S) (a b : ℝ) :
    volume (box γ S a b) = angular γ ((b-a)/2) S :=
  have t : box γ S a b =ᵐ[volume] (γ ⁻¹' S ∩ strip Z ((b-a)/2) ((b+a)/2)) :=
    (ae_edge Z a).mono fun z hz => by
      apply propext
      simp only [box,mem_inter_iff,mem_preimage,mem_Ico,strip,mem_ofPred_eq,abs_lt]
      exact and_congr_right fun _ => by constructor <;> intro H <;> constructor <;> grind
  (measure_congr t).trans (translate_angular γ _ _ hs)

theorem box_support {S : Set GalQ} {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    ∀ z ∈ box γ S a b, |Z.pos z| ≤ 1 :=
  fun _ hz => abs_le.mpr ⟨ha.trans hz.2.1,hz.2.2.le.trans hb⟩

namespace StableSet

theorem segment (a b : ℝ) : StableSet γ M (Z.pos ⁻¹' Ico a b) :=
  have invariant {x y : ℝ} (h : |y-x| < |x-a|) (k : |y-x| < |x-b|) :
      y ∈ Ico a b ↔ x ∈ Ico a b := by
    simp only [mem_Ico,lt_abs,abs_lt] at h k ⊢
    grind
  have shift (x c : ℝ) (z : Z) (h : Z.pos z = x) (q : x ≠ c) :
      ∀ᶠ z' in 𝓝 z, |Z.pos z' - x| < |x - c| :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [h,sub_eq_zero] using q)
  ⟨measurableSet_Ico.preimage Z.continuous_pos.measurable,
    ((ae_edge Z a).and (ae_edge Z b)).mono fun z h =>
      ((shift _ a z rfl h.1).and (shift _ b z rfl h.2)).mono fun _ e =>
        invariant e.1 e.2,
    {a,b}, .of_forall fun _ z u _ e => by
      apply invariant
      · simpa [Z.pos_mul] using e a (by simp)
      · simpa [Z.pos_mul] using e b (by simp)⟩

theorem cone {S : Set GalQ} (h : IsClopen S)
    (inv : ∀ᶠ n in atTop, ∀ σ u : GalQ, u ∈ (adjusted M).level n → (σ*u ∈ S ↔ σ ∈ S)) :
    StableSet γ M (γ ⁻¹' S) :=
  have c := h.preimage (show Continuous γ from γ.continuous)
  ⟨c.2.measurableSet, .of_forall fun z => by
    by_cases hz : z ∈ γ ⁻¹' S
    · exact (c.2.eventually_mem hz).mono fun _ hu => iff_of_true hu hz
    · exact (c.compl.2.eventually_mem hz).mono fun _ hu => iff_of_false hu hz,
    ∅, inv.mono fun _ e z u hu _ => by rw [mem_preimage,map_mul]; exact e _ _ hu⟩

end StableSet
end OrdinaryGeometry.Cosets
end
end

/- LevelCells -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open Matrix OrdinaryGeometry.Frames

variable {H : Subgroup GalQ} {d : ℕ}

namespace RegularSystem

theorem level_inside (h : RegularSystem H M) :
    ∀ᶠ n in atTop, (adjusted M).level n ≤ H :=
  have nz : ∃ σ : GalQ, (adjusted M).form 0 σ ⬝ᵥ (adjusted M).f ≠ 0 :=
    not_forall.mp (fun t => h.nonzero ((adjusted M).faithful _ t))
  let ⟨σ,p⟩ := nz
  let ⟨d,q⟩ := not_forall.mp (mt PadicInt.ext_of_toZModPow.mp p)
  have inside (τ) (v : (adjusted M).form 0 τ ⬝ᵥ (adjusted M).f ≠ 0) : τ ∈ H :=
    Classical.byContradiction fun ht =>
      v (by simpa only [entry,map_one,one_mulVec] using h.off ht H.one_mem)
  (eventually_ge_atTop d).mono fun n hn u hu =>
    (H.mul_mem_cancel_left (inside σ p)).mp <|
      inside (σ*u) fun e => q (by
        rw [← residue_dot, ← (adjusted M).residue_form_mul
          ((adjusted M).antitone_level hn hu) 0 σ,residue_dot,e])

theorem stable_H (h : RegularSystem H M) :
    StableSet γ M (γ ⁻¹' (H : Set GalQ)) :=
  StableSet.cone h.cl (h.level_inside.mono fun _ e _ _ hu => H.mul_mem_cancel_right (e hu))

theorem cell_shift (h : RegularSystem H M)
    (A : Partition (H : Set GalQ) (rowMap M) d) :
    ∀ᶠ n in atTop, ∀ σ u : GalQ, u ∈ (adjusted M).level n → A.cell (σ*u) = A.cell σ :=
  (h.level_inside.and (eventually_ge_atTop (d+1))).mono fun _ e σ u hu =>
    (A.equiv _ _).mpr <| Prod.ext
      (by simp only [code, decide_eq_decide]; exact H.mul_mem_cancel_right (e.1 hu))
      ((adjusted M).residue_form_mul ((adjusted M).antitone_level e.2 hu) 0 σ)

theorem stable_cell (h : RegularSystem H M)
    (A : Partition (H : Set GalQ) (rowMap M) d) (i : Fin A.size) :
    StableSet γ M (γ ⁻¹' {x | A.cell x = i}) :=
  StableSet.cone (A.clopen i) ((h.cell_shift A).mono fun _ e σ u hu =>
    by simp only [mem_ofPred_eq,e σ u hu])

end RegularSystem

end OrdinaryGeometry.Cosets
end
end

/- FullFrame -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open OrdinaryGeometry.Frames

variable {H : Subgroup GalQ} {d : ℕ}

theorem mass_univ (A : Partition (H : Set GalQ) (rowMap M) d)
    (μ : Measure GalQ) [IsFiniteMeasure μ] :
    ∑ i, A.mass μ i = μ.real univ :=
  by simpa [Frames.Partition.mass] using
    sum_measureReal_preimage_singleton (μ := μ) Finset.univ (f := A.cell)
      (fun i _ => (A.clopen i).2.measurableSet)

theorem RegularSystem.fullFrame (h : RegularSystem H M) (surj : Function.Surjective γ) :
    ∃ (d : ℕ) (A : Partition (H : Set GalQ) (rowMap M) d), Nonempty A.choices :=
  let μ := angular γ (1/4)
  have p : 0 < μ.real (H : Set GalQ) := angular_pos surj (by norm_num) h.cl.2 ⟨1,H.one_mem⟩
  let ⟨d,A,t⟩ := h.catalog surj (1/4) p
  have nz : (101 : ℤ_[101])^d ≠ 0 := pow_ne_zero _ (by norm_num)
  have z : ∑ i, |A.mass μ i - A.mass μ i| ≤ μ.real (H : Set GalQ) / 4 :=
    by simpa using div_nonneg p.le (by norm_num : (0 : ℝ) ≤ 4)
  have mass : μ.real (H : Set GalQ)ᶜ + μ.real (H : Set GalQ) ≤ ∑ i, A.mass μ i :=
    by rw [mass_univ, measureReal_compl h.cl.2.measurableSet, sub_add_cancel]
  let ⟨a,pick,_⟩ := robust_pick _ _ nz p t (fun _ => le_rfl) (fun _ => measureReal_nonneg)
    z mass
  ⟨d,A,⟨a,pick⟩⟩

theorem RegularSystem.dim_pos (h : RegularSystem H M) : 0 < M.s :=
  let ⟨i,_⟩ := Function.ne_iff.mp h.nonzero
  Nat.zero_lt_of_lt i.isLt

end OrdinaryGeometry.Cosets
end
end

/- MainFrame -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open OrdinaryGeometry.Frames

variable {H : Subgroup GalQ} {d : ℕ}

namespace MainFrame

variable (γ : Z →ₜ* GalQ) (A : Partition (H : Set GalQ) (rowMap M) d)
    (a : A.choices)

def block (i : Fin M.s) : Set Z :=
  box γ {x | A.cell x = a.val i} (1/2) 1

def term (i : Fin M.s) : Z → ℝ :=
  (block γ A a i).indicator (fun _ => (volume.real (block γ A a i))⁻¹)

def strength : Z → ℝ := ∑ i, term γ A a i

theorem block_meas (i) : MeasurableSet (block γ A a i) :=
  box_meas (A.clopen (a.val i)).2.measurableSet _ _

theorem stable_block (h : RegularSystem H M) (i) :
    StableSet γ M (block γ A a i) :=
  (h.stable_cell A (a.val i)).inter (StableSet.segment _ _)

theorem term_step (h : RegularSystem H M) (i) :
    Step γ M (term γ A a i) :=
  (stable_block γ A a h i).constant (inv_nonneg.mpr measureReal_nonneg)
    (box_support (by norm_num) le_rfl)

theorem strength_step (h : RegularSystem H M) :
    Step γ M (strength γ A a) :=
  Step.sum _ fun i _ => term_step γ A a h i

theorem block_volume (surj : Function.Surjective γ) (i) :
    0 < volume.real (block γ A a i) :=
  by
    rw [Measure.real,block,box_mass (A.clopen (a.val i)).2.measurableSet]
    exact angular_pos surj (by norm_num) (A.clopen (a.val i)).2
      ⟨A.center (a.val i), A.sec _⟩

theorem block_finite (i) : volume (block γ A a i) ≠ ∞ :=
  by
    rw [block,box_mass (A.clopen (a.val i)).2.measurableSet]
    exact measure_ne_top _ _

theorem term_integrable (i) : Integrable (term γ A a i) :=
  (integrable_indicator_iff (block_meas γ A a i)).mpr
    (integrableOn_const (block_finite γ A a i))

theorem term_integral (surj : Function.Surjective γ) (i) : ∫ z, term γ A a i z = 1 :=
  by
    rw [term,integral_indicator_const _ (block_meas γ A a i),smul_eq_mul]
    exact mul_inv_cancel₀ (block_volume γ A a surj i).ne'

theorem strength_integral (surj : Function.Surjective γ) :
    ∫ z, strength γ A a z = (M.s : ℝ) :=
  by
    simp only [strength,Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => term_integrable γ A a i)]
    simp [term_integral γ A a surj]

theorem cover {z} (nz : strength γ A a z ≠ 0) : ∃ i, z ∈ block γ A a i :=
  Classical.byContradiction fun no =>
    nz (by
      simp only [strength, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ =>
        indicator_of_notMem (fun hz => no ⟨i,hz⟩) _)

theorem cut (i) :
    (block γ A a i).indicator (strength γ A a) = term γ A a i :=
  funext fun z => by
    by_cases hz : z ∈ block γ A a i
    · rw [indicator_of_mem hz, strength, Finset.sum_apply, Finset.sum_eq_single i]
      · intro j _ ne
        have notmem : z ∉ block γ A a j := fun hj =>
          ne (a.property.inj ((show A.cell (γ z) = a.val j from hj.1).symm.trans hz.1))
        exact indicator_of_notMem notmem _
      · simp
    · rw [indicator_of_notMem hz,term,indicator_of_notMem hz]

theorem test_zero {z : Z} (hz : Z.pos z < 1/2) : strength γ A a z = 0 :=
  Classical.byContradiction fun nz =>
    let ⟨_,u⟩ := cover γ A a nz
    hz.not_ge u.2.1

end MainFrame
end OrdinaryGeometry.Cosets
end
end

/- EdgeCost -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

def strips (Z : Flow) (J : Finset ℝ) (B r : ℝ) (z : Z) :=
  ∑ a ∈ J, (strip Z (2*r) a).indicator (fun _ => B) z

theorem strips_cost (Z : Flow) (J : Finset ℝ) (B : ℝ) {r : ℝ} (p : 0 < r) :
    Integrable (strips Z J B r) ∧
    ∫ z, strips Z J B r z = 4 * J.card * B * r :=
  let v (a : ℝ) := (strip Z (2*r) a).indicator (fun _ => B)
  have int (a) (_ : a ∈ J) : Integrable (v a) :=
    (integrable_indicator_iff (strip_open _ _).measurableSet).mpr
      (integrableOn_const (by rw [strip_volume]; exact ENNReal.ofReal_ne_top))
  have eqWitness (a : ℝ) : ∫ z, v a z = 4*r*B := by
    unfold v
    rw [integral_indicator_const _ (strip_open _ _).measurableSet,
      smul_eq_mul,Measure.real,strip_volume,ENNReal.toReal_ofReal (by positivity)]
    ring
  ⟨integrable_finsetSum J int,by
    change (∫ z, ∑ a ∈ J, v a z) = _
    rw [integral_finsetSum J int]
    simp only [eqWitness,Finset.sum_const,nsmul_eq_mul]
    ring⟩

theorem strips_dominate {J : Finset ℝ} {B r x : ℝ} (b : 0 ≤ B)
    (p : 0 < r) (z : Z) (small : x ≤ B)
    (vanish : (∀ a ∈ J, r < |Z.pos z - a|) → x = 0) :
    x ≤ strips Z J B r z :=
  let v (a : ℝ) := (strip Z (2*r) a).indicator (fun _ => B) z
  have pos (a) (_ : a ∈ J) : 0 ≤ v a := indicator_nonneg (fun _ _ => b) _
  by
    by_cases h : ∀ a ∈ J, r < |Z.pos z - a|
    · exact (vanish h).trans_le (Finset.sum_nonneg pos)
    · push Not at h
      obtain ⟨a,ma,da⟩ := h
      have m : z ∈ strip Z (2*r) a := show |Z.pos z - a| < 2*r from by linarith
      exact small.trans ((indicator_of_mem m (fun _ => B)).symm.trans_le
        (Finset.single_le_sum pos ma))

theorem strips_tiny (J : Finset ℝ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 4 * J.card * B * exp (-((n^2 : ℕ) : ℝ)) ≤
      exp (-√((n^2 : ℕ) : ℝ)) :=
  have t := (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * J.card * B)
  (t.and (eventually_ge_atTop 2)).mono fun n h =>
    (mul_le_mul_of_nonneg_right h.1 (exp_pos _).le).trans (by
      push_cast
      rw [Function.comp_apply,← exp_add, sqrt_sq (by positivity), exp_le_exp]
      have v : (2 : ℝ) ≤ n := by exact_mod_cast h.2
      nlinarith)

end OrdinaryGeometry.Cosets
end
end

/- StepFine -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

namespace Step

theorem steady (h : Step T.galois M f) :
    ∀ᶠ n : ℕ in atTop, ∀ N,
      T.Steady {u | |Z.pos u| ≤ exp (-((n^2 : ℕ) : ℝ))} ((adjusted M).level n)
        (exp (-√((n^2 : ℕ) : ℝ))) ((h.style (adjusted M)).marks c N n T.galois) :=
  let ⟨J,t⟩ := h.edges
  let ⟨B,hB⟩ := h.bound.bounded
  have b := (abs_nonneg _).trans (hB 1)
  (t.and (strips_tiny J B)).mono fun n e N =>
    let r := exp (-((n^2 : ℕ) : ℝ))
    have p : 0 < r := exp_pos _
    let v := strips_cost Z J B p
    ⟨_,v.1,v.2.trans_le e.2, fun z u hu m => by
      change d2 (f (z*u) • c.mark N n ((adjusted M).form 0 (T.galois (z*u))) 0)
        (f z • c.mark N n ((adjusted M).form 0 (T.galois z)) 0) ≤ _
      rw [map_mul,c.mark_congr ((adjusted M).residue_form_mul m 0 (T.galois z)),
        d2_smul_smul _ (h.pos _) (h.pos _)]
      refine (mul_le_of_le_one_right (abs_nonneg _) (c.norm_mark_le ..)).trans
        (strips_dominate b p z ?_ ?_)
      · have a := le_of_abs_le (hB (z*u))
        have w := le_of_abs_le (hB z)
        exact abs_le.mpr ⟨by linarith [h.pos (z*u)],by linarith [h.pos z]⟩
      · intro away
        rw [e.1 z u m (fun a ha => (show |Z.pos u| ≤ r from hu).trans_lt (away a ha)),
          sub_self,abs_zero]⟩

theorem marking (h : Step T.galois M f) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 0 < N → 10*N ≤ n →
      IsMarking (n^2 : ℕ) (log ((n^2 : ℕ) : ℝ))
        ((h.style (adjusted M)).marks c N n T.galois) :=
  let ⟨B,hB⟩ := h.bound.bounded
  have t : Tendsto (fun n : ℕ => ((n^2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  ((adjusted M).eventually_slack.and ((t.eventually_ge_atTop (B^4*gauss4)).and
    ((Real.tendsto_log_atTop.comp t).eventually_ge_atTop 1))).mono fun n e N p l =>
      let a := (h.style (adjusted M)).isMarking c p (e.1 N l) T.galois.continuous
        (fun z => le_of_abs_le (hB z)) h.support
      ⟨a.measurable,a.neutral,a.mean_eq,fun z => Boxes.momentLE_mono (a.moment z) e.2.1,
        fun nz => (a.support nz).trans e.2.2⟩

theorem fine (h : Step T.galois M f) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 0 < N → 10*N ≤ n →
      T.Fine (n^2) ((adjusted M).level n) ((h.style (adjusted M)).marks c N n T.galois) :=
  let ⟨C,p,t⟩ := (adjusted M).tame_level
  ((eventually_ge_atTop C).and ((h.marking T c).and (h.steady T c))).mono
    fun n e N q l =>
      ⟨e.2.1 N q l,t n (p.trans_le e.1) _ (by
        exact_mod_cast (show C*n ≤ n^2 by rw [sq]; exact Nat.mul_le_mul_right _ e.1)),
       e.2.2 N⟩

end Step
end OrdinaryGeometry.Cosets
end
end

/- PrimeCarry -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set Matrix Real
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

theorem circle_carry (q p : ℕ) (u : UnitAddCircle) :
    ∃ e : ℤ, e ∈ Finset.Icc 0 (p : ℤ) ∧ lead q (p • u) = p • lead q u + e :=
  QuotientAddGroup.induction_on u fun x =>
    let e := ⌊(q : ℝ) * (p*x)⌋ - p*⌊(q : ℝ) * x⌋
    have le : 0 ≤ e :=
      sub_nonneg.mpr (Int.le_floor.mpr (by
        push_cast
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)))
    have upper : e ≤ p :=
      sub_le_iff_le_add.mpr (Int.floor_le_floor (show (q : ℝ)*(p*x) ≤
          ↑((p : ℤ) + (p : ℤ)*⌊(q : ℝ)*x⌋) from by
          push_cast
          rw [mul_left_comm]
          nlinarith [mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (q*x)).le
            (Nat.cast_nonneg (α := ℝ) p)]) |>.trans_eq (Int.floor_intCast _))
    ⟨e,Finset.mem_Icc.mpr ⟨le,upper⟩,by
      change lead q (p • (x : UnitAddCircle)) = p • lead q (x : UnitAddCircle) + e
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul,Motives.Digit.lead_coe,Motives.Digit.lead_coe,
        nsmul_eq_mul]
      simp only [e,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
      ring⟩

variable {L : Lin} [World L] {R : Digits L 101} (c : Lead R) {N n : ℕ}

def carryError (N p : ℕ) : ℝ :=
  (2*c.C + 2*√(logb 101 (p+1) + 1)) / √N

theorem carry_estimate {x y : State 101 → UnitAddCircle}
    (hx : IsVariable N x) (hy : IsVariable N y) {p : ℕ}
    (e : ∀ u, x u = p • y u) :
    d2 (c.flag N x) (c.flag N y) ≤ carryError c N p :=
  let E := Finset.Icc (0 : ℤ) (p : ℤ)
  let f (u) := (circle_carry (101^N) p (y u)).choose
  have b (u) : f u ∈ E := (circle_carry (101^N) p (y u)).choose_spec.1
  have t (u) : lead (101^N) (x u) = p • lead (101^N) (y u) + f u :=
    by rw [e]; exact (circle_carry (101^N) p (y u)).choose_spec.2
  have card : E.card = p+1 := by unfold E; rw [Int.card_Icc]; omega
  have d := R.d2_flag_le_of_carry (e := f) hx.reads_lead hy.reads_lead b
    (fun u v h k => by rw [t u,t v,h,k])
  have close := c.d2_le_of_lead hx d
  by
    refine (d2_triangle _ _ _).trans ((add_le_add close ((d2_comm _ _).trans_le (c.near hy))).trans ?_)
    rw [card,carryError]
    push_cast
    exact le_of_eq (by ring)

end OrdinaryGeometry.Cosets
end
end

/- CarryForm -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set Matrix Real
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {L : Lin} [World L] {R : Digits L 101} (c : Lead R) (M : Coefs 101)
  {N n p : ℕ} {σ : GalQ}

theorem scalar_row (hp : p.Prime) (ne : p ≠ 101) (h : IsFrobMod p σ) :
    p • (adjusted M).form 0 σ = M.form 0 σ :=
  (congrArg (fun v : Fin M.s → ℤ_[101] => p • v) (adjusted_form M 0 σ)).trans <| by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[101],smul_smul, scalar_mod hp ne h, one_smul]

theorem mark_carry (hn : 0 < N) (hs : N + M.slack ≤ n)
    (ht : N + (adjusted M).slack ≤ n)
    (hp : p.Prime) (ne : p ≠ 101) (h : IsFrobMod p σ) :
    d2 (c.mark N n (M.form 0 σ) 0) (c.mark N n ((adjusted M).form 0 σ) 0) ≤
      carryError c N p :=
  have va := (M.ample hn hs 0 σ).variesOn (r := 0) le_rfl (k := fun _ => ()) (fun _ _ _ => rfl)
  have vb := ((adjusted M).ample hn ht 0 σ).variesOn (r := 0) le_rfl
    (k := fun _ => ()) (fun _ _ _ => rfl)
  have eqWitness (u : State 101) :
      coefficient 0 n (M.form 0 σ) u = p • coefficient 0 n ((adjusted M).form 0 σ) u := by
    rw [coefficient_eq,coefficient_eq,← map_nsmul,← smul_dotProduct,scalar_row M hp ne h]; rfl
  by simpa [SlidingFunctions.Lead.mark] using carry_estimate c va.isVariable vb.isVariable eqWitness

theorem recenter (a : ℝ) (N n : ℕ) (σ τ : GalQ) :
    R.gate (M.gate 0 n τ⁻¹) • (a • c.mark N n (M.form 0 (σ*τ⁻¹)) 0) =
      a • c.mark N n (M.form 0 σ) 0 :=
  by rw [Flag.aut_smul,c.galois_mark, inv_inv, inv_mul_cancel_right]

end OrdinaryGeometry.Cosets
end
end

/- RawMarks -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

variable {L : Lin} [World L] {R : Digits L 101} (c : Lead R) (P : Coefs 101)
    (γ : Z →ₜ* GalQ) {N n : ℕ}

def raw (N n : ℕ) (z : Z) := c.mark N n (P.form 0 (γ z)) 0

def weighed (N n : ℕ) (f : Z → ℝ) (z : Z) := f z • raw c P γ N n z

theorem raw_bound (hn : 0 < N) (hs : N + P.slack ≤ n) :
    BddFlags (raw c P γ N n) :=
  ⟨c.measurable_mark (K := ∅) (b := fun z : Z => P.form 0 (γ z)) (δ := 0)
     (fun _ => P.ample hn hs 0 _)
     (((P.continuous_residue_form n 0).comp γ.continuous).measurable)
     (fun _ _ _ _ => rfl) (fun _ => measurable_const),
    1, fun _ => c.norm_mark_le ..⟩

theorem raw_neutral (N n : ℕ) (z : Z) :
    (raw c P γ N n z).In (Neutral ·) :=
  c.neutral_mark _ _ _ _

theorem raw_norm (N n : ℕ) (z : Z) : ‖raw c P γ N n z‖ ≤ 1 :=
  c.norm_mark_le ..

theorem weighed_marked (h : Step γ M f) (hn : 0 < N) (hs : N + P.slack ≤ n) :
    Marked (weighed c P γ N n f) :=
  ⟨(raw_bound c P γ hn hs).smul h.bound,
   1,fun z nz => h.support z (by intro e; exact nz (by simp [weighed,e]))⟩

theorem weighed_norm (h : Step γ M f) (N n) (z : Z) :
    ‖weighed c P γ N n f z‖ ≤ f z :=
  (Flag.norm_smul _ (h.pos z)).trans_le
    (mul_le_of_le_one_right (h.pos z) (raw_norm c P γ N n z))

end OrdinaryGeometry.Cosets
end
end

/- MainBessel -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open OrdinaryGeometry.Frames

variable {H : Subgroup GalQ} {d : ℕ}

namespace MainFrame

variable (γ : Z →ₜ* GalQ) (A : Partition (H : Set GalQ) (rowMap M) d)
    (a : A.choices)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

def output (N n : ℕ) (z : Z) :=
  T.avg (weighed c (adjusted M) T.galois N n (strength T.galois A a)) 0 z

def ceiling (N : ℕ) (z : Z) :=
  √(∑ i, T.total (term T.galois A a i) z ^ 2)
    + c.C / √N * T.total (strength T.galois A a) z

variable [Averaging L]

theorem upper (h : RegularSystem H M) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 10*N ≤ n → ∀ z, ‖output A a T c N n z‖ ≤ ceiling A a T c N z :=
  (((A.fits_one c a).and (eventually_gt_atTop 0)).and
    (eventually_ge_atTop (adjusted M).slack)).mono fun N e n hn z =>
    let ⟨ρ,y,orth,est⟩ := e.1.1 n hn
    have pos := strength_step T.galois A a h
    have hs : N + (adjusted M).slack ≤ n := by omega
    have m := raw_bound c (adjusted M) T.galois e.1.2 hs
    have b := T.avg_bessel m pos.confined 0 z pos.pos (raw_neutral c (adjusted M) T.galois N n) orth
      (block_meas T.galois A a) (fun _ nz => cover T.galois A a nz)
      (fun i ζ hζ => est i (T.galois ζ) hζ.1)
    by simp only [cut] at b; exact b

theorem limit_term (h : RegularSystem H M) (i) :
    Tendsto (T.total (term T.galois A a i)) (comap Z.pos atTop) (𝓝 1) :=
  have t := term_step T.galois A a h i
  by
    rw [← term_integral T.galois A a T.surjective i]
    exact T.tendsto_total t.confined t.cont

theorem limit_strength (h : RegularSystem H M) :
    Tendsto (T.total (strength T.galois A a)) (comap Z.pos atTop) (𝓝 (M.s : ℝ)) :=
  have t := strength_step T.galois A a h
  by
    rw [← strength_integral T.galois A a T.surjective]
    exact T.tendsto_total t.confined t.cont

theorem limit_ceiling (h : RegularSystem H M) {I : Type} {l : Filter I} {z : I → Z} {N : I → ℕ}
    (hn : Tendsto N l atTop) (hz : Tendsto z l (comap Z.pos atTop)) :
    Tendsto (fun u => ceiling A a T c (N u) (z u)) l (𝓝 (√(M.s : ℝ))) :=
  have sum := tendsto_finsetSum Finset.univ fun i _ =>
    ((limit_term A a T h i).comp hz).pow 2
  have sm : Tendsto (fun u => c.C / √(N u)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hn))
  by
    simpa [ceiling,Function.comp_def] using
      sum.sqrt.add (sm.mul ((limit_strength A a T h).comp hz))

end MainFrame
end OrdinaryGeometry.Cosets
end
end

/- Typical -/
section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryReduction

variable {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]

/-- Eventual bounds on a moving domain, up to a set of vanishing outer measure. -/
def typical : Filter (ℕ × X) where
  sets := {s | ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (μ n).real {x | (n,x) ∉ s} ≤ δ}
  univ_sets := fun δ p => .of_forall fun _ => by simpa using p.le
  sets_of_superset := fun {s t} h le δ p =>
    (h δ p).mono fun _ e =>
      (measureReal_mono (fun _ m => mt (@le _) m)).trans e
  inter_sets := fun {s t} h k δ p =>
    ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun n e =>
      have incl : {x | (n,x) ∉ s ∩ t} ⊆ {x | (n,x) ∉ s} ∪ {x | (n,x) ∉ t} :=
        fun _ a => not_and_or.mp a
      (measureReal_mono incl).trans ((measureReal_union_le _ _).trans
        ((add_le_add e.1 e.2).trans_eq (add_halves δ)))

theorem typical_eventually {P : ℕ × X → Prop} :
    (∀ᶠ u in typical μ, P u) ↔
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (μ n).real {x | ¬ P (n,x)} ≤ δ := Iff.rfl

theorem typical_of_ae {P : ℕ × X → Prop}
    (h : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, P (n,x)) : ∀ᶠ u in typical μ, P u :=
  (typical_eventually μ).mpr fun _ p =>
    h.mono fun _ t => by rw [Measure.real, ae_iff.mp t, ENNReal.toReal_zero]; exact p.le

theorem typical_fst : Tendsto Prod.fst (typical μ) atTop :=
  by
    rw [tendsto_def]
    intro s h
    exact typical_of_ae μ ((show ∀ᶠ n in atTop, n ∈ s from h).mono fun _ m =>
      .of_forall fun _ => m)

theorem typical_markov {f : ℕ → X → ℝ}
    (pos : ∀ᶠ n in atTop, 0 ≤ᵐ[μ n] f n)
    (int : ∀ᶠ n in atTop, Integrable (f n) (μ n))
    (lim : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∫ x, f n x ∂μ n ≤ δ)
    {ε : ℝ} (p : 0 < ε) : ∀ᶠ u in typical μ, f u.1 u.2 < ε :=
  (typical_eventually μ).mpr fun δ q =>
    ((pos.and int).and (lim _ (mul_pos p q))).mono fun _ e =>
      have t := mul_meas_ge_le_integral_of_nonneg e.1.1 e.1.2 ε
      (measureReal_mono (fun _ h => le_of_not_gt h)).trans
        (le_of_mul_le_mul_left (t.trans e.2) p)

theorem typical_l1 {f : ℕ → X → ℝ} {a : ℕ → ℝ}
    (int : ∀ᶠ n in atTop, Integrable (fun x => |f n x - a n|) (μ n))
    (lim : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∫ x, |f n x - a n| ∂μ n ≤ δ) :
    Tendsto (fun u => f u.1 u.2 - a u.1) (typical μ) (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun _ p =>
    (typical_markov μ (.of_forall fun _ => .of_forall fun _ => abs_nonneg _) int lim p).mono
      fun _ e => by simpa [Real.dist_eq] using e

end OrdinaryReduction
end
end

/- TypicalBand -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryReduction

variable (Z : Flow) (ξ : ℕ → ℝ)

def bandMeasure (n : ℕ) : Measure Z := volume.restrict (unitBand Z (ξ n))

theorem band_volume (a : ℝ) : volume (unitBand Z a) = 1 :=
  by simp [unitBand, Z.volume_preimage_pos]

instance band_finite (n : ℕ) : IsProbabilityMeasure (bandMeasure Z ξ n) :=
  ⟨by simp [bandMeasure]⟩

abbrev onBands := typical (bandMeasure Z ξ)

theorem eventually_band : ∀ᶠ u in onBands Z ξ, u.2 ∈ unitBand Z (ξ u.1) :=
  typical_of_ae _ (.of_forall fun n =>
    ae_restrict_mem (s := unitBand Z (ξ n)) (μ := volume)
      (measurableSet_Ico.preimage Z.continuous_pos.measurable))

theorem band_recedes (lim : Tendsto ξ atTop atTop) :
    Tendsto Prod.snd (onBands Z ξ) (comap Z.pos atTop) :=
  tendsto_comap_iff.mpr (tendsto_atTop_mono' _ ((eventually_band Z ξ).mono
    fun _ e => e.1) (lim.comp (typical_fst _)))

theorem band_nonempty {P : ℕ × Z → Prop} (h : ∀ᶠ u in onBands Z ξ, P u) :
    ∀ᶠ n in atTop, ∃ z, P (n,z) :=
  ((typical_eventually _).mp h (1/2) (by norm_num)).mono fun n e =>
    Classical.byContradiction fun no =>
      have t : {x : Z | ¬ P (n,x)} = univ := Set.eq_univ_of_forall (not_exists.mp no)
      by rw [t,probReal_univ] at e; norm_num at e

theorem uniform_band {P : Z → Prop} (lim : Tendsto ξ atTop atTop)
    (h : ∀ᶠ z in comap Z.pos atTop, P z) :
    ∀ᶠ n in atTop, ∀ z ∈ unitBand Z (ξ n), P z :=
  let ⟨s,t,b⟩ := h
  let ⟨a,p⟩ := eventually_atTop.mp (show ∀ᶠ x in atTop, x ∈ s from t)
  (lim.eventually_ge_atTop a).mono fun _ e _ hz => b (p _ (e.trans hz.1))

end OrdinaryReduction
end
end

/- GeometricDirect -/
section
open MainClauses.AbelianCuspForms CategoryTheory
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.Fibre

/-- Only geometric input fields of the upstream package enter this application. -/
theorem geometric_direct (h : FromFermatFiles)
    (comm : ∀ (R : Type) [CommRing R] (X : AbelianScheme R), IsCommMonObj X.X) : GeometricLaws :=
  have rp : St_rank_points := rank_points infinitesimal h.rank_dvd h.dimension
  have ds : St_degree_size := degree_size rp h.finite_subgroup kernel_size lift
  have ch : St_charpoly := charpoly h.degree_form resultant MainClauses.AbelianCuspForms.integral sizes det_aeval
    ds lift h.count end_ring
  have weil : St_weil_bound := h.weil_bound inequality lift (adjoint_trace det_aeval)
    (power_roots MainClauses.IntegralRep.trace_pow) coord_exists end_ring
    power_bound ch rp kernel_size
  have red : St_reduction := reduction h.good_model
    (specialise place_above h.torsion_rigid base_hom) h.frobenius_end h.count
  ⟨h.count,end_ring,ch,weil,red,comm⟩

end OrdinaryGeometry.Fibre
end
end

/- LocalLabels -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

def localLabels (t : ℝ) : Set (PrimePlace L) := labels T 2 t (fun _ => univ)

theorem local_labels_finite (t : ℝ) : weights D (localLabels T t) ≠ ∞ :=
  label_finite T 2 t (fun _ => univ)

theorem local_labels_meas (t : ℝ) : MeasurableSet (localLabels T t) :=
  measurable_labels T _ _ fun _ => MeasurableSet.univ

theorem local_labels_bound (t : ℝ) :
    (weights D).real (localLabels T t) ≤ log 4 * exp (2*2) :=
  by
    rw [localLabels,label_real]
    simpa [event] using interval_weight 2 t

def relative (z : Z) (ω : PrimePlace L) : Z := T.θ ω * z⁻¹

theorem relative_meas (z : Z) : Measurable (relative T z) :=
  T.measurable_θ.mul measurable_const

theorem relative_pos (z : Z) (ω) : Z.pos (relative T z ω) = log ω.1 - Z.pos z :=
  by simp [relative,T.pos_θ,sub_eq_add_neg]

theorem local_integrable (z : Z) {F : PrimePlace L → ℝ} (b : BddReal F)
    (s : ∀ ω, F ω ≠ 0 → |Z.pos (relative T z ω)| ≤ 1) :
    Integrable F (weights D) :=
  letI : IsFiniteMeasure ((weights D).restrict (localLabels T (Z.pos z))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (local_labels_finite T _).lt_top⟩
  have t : Function.support F ⊆ localLabels T (Z.pos z) :=
    fun ω e => ⟨mem_interval.mpr ((show |log ω.1 - Z.pos z| ≤ 1 from
      by rw [← relative_pos T]; exact s ω e).trans_lt (by norm_num)),mem_univ _⟩
  (integrableOn_iff_integrable_of_support_subset t).mp b.integrable

theorem integrable_step (h : Step γ M f) (z : Z) :
    Integrable (fun ω => f (relative T z ω)) (weights D) :=
  local_integrable T z (h.bound.comp (relative_meas T z)) (fun _ => h.support _)

theorem compare_load {F : PrimePlace L → ℝ} (z : Z) (h : Step γ M f) {b : ℝ}
    (pos : ∀ ω, 0 ≤ F ω)
    (le : ∀ᵐ ω ∂weights D, F ω ≤ f (relative T z ω) * b) :
    ∫ ω, F ω ∂weights D ≤ T.total f z * b :=
  by
    rw [Frobenius.total,← integral_mul_const]
    exact integral_mono_of_nonneg (.of_forall pos) ((integrable_step T h z).mul_const b) le

theorem norm_le_total [Averaging L] (P : Coefs 101) (h : Step γ M f)
    {N n : ℕ} (p : 0 < N) (hs : N + P.slack ≤ n) (z : Z) :
    ‖T.avg (weighed c P γ N n f) 0 z‖ ≤ T.total f z :=
  (T.norm_avg_le (weighed_marked c P γ h p hs) 0 z).trans
    (integral_mono_of_nonneg (.of_forall fun _ => Flag.norm_nonneg _)
      (integrable_step T h z) (.of_forall fun _ => weighed_norm c P γ h _ _ _))

end OrdinaryGeometry.Cosets
end
end

/- Calibration -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set Matrix Real
open scoped Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {L : Lin} [World L] {R : Digits L 101} (c : Lead R)

def calError (N n : ℕ) := (2*c.C + 2*√(√n+4))/√N

theorem cal_bound {p N n : ℕ} (hp : 0 < p) (h : log p ≤ √n+2) :
    carryError c N p ≤ calError c N n :=
  have pp : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have t : log ((p : ℝ)+1) ≤ log 2 + log p :=
    (log_le_log (by positivity) (show (p : ℝ)+1 ≤ 2*p by linarith)).trans_eq
      (log_mul (by norm_num) (by positivity))
  have b : logb 101 (p+1) + 1 ≤ √n + 4 :=
    have v := div_le_self (log_nonneg (show 1 ≤ (p : ℝ)+1 by linarith))
      OrdinaryReduction.Grid.log_lower
    by rw [Real.logb]; linarith [log_two_lt_d9]
  div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt b) (by norm_num)))
    (sqrt_nonneg _)

theorem cal_tiny (K : ℕ) :
    Tendsto (fun N => calError c N (K*N)) atTop (𝓝 0) :=
  have grow := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have vanish (a : ℝ) : Tendsto (fun N : ℕ => a / √N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  have u : Tendsto (fun N : ℕ => √((K*N : ℕ) : ℝ) / N) atTop (𝓝 0) :=
    (vanish (√K)).congr' ((eventually_gt_atTop 0).mono fun n hn => by
      push_cast
      rw [Real.sqrt_mul (by positivity)]
      have e : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
      field_simp
      rw [e])
  have v : Tendsto (fun N : ℕ => (√((K*N : ℕ) : ℝ)+4)/N) atTop (𝓝 0) := by
    simpa [add_div] using u.add
      (tendsto_const_nhds (x := (4 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  have w : Tendsto (fun N : ℕ => √(√((K*N : ℕ) : ℝ)+4)/√N) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact v.sqrt.congr' (.of_forall fun _ => Real.sqrt_div (by positivity) _)
  by simpa [calError, add_div, mul_div_assoc] using (vanish (2*c.C)).add (w.const_mul 2)

end OrdinaryGeometry.Cosets
end
end

/- CarryFlow -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

omit [Sheaves L] [Places L] in
theorem auto_marked {m : Z → L.SubspaceFlag} (h : Marked m) (τ : Aut L) :
    Marked (fun z => τ • m z) :=
  ⟨h.toBddFlags.aut τ, h.support.imp fun _ k z e =>
    k z (fun t => e (by simp [t]))⟩

theorem compare_avatars [Averaging L] {m m' : Z → L.SubspaceFlag}
    (h : Marked m) (h' : Marked m') (σ τ : Aut L) (z : Z) :
    |‖T.avg m 0 z‖ - ‖T.avg m' 0 z‖| ≤
      T.total (fun u => d2 (σ • m u) (τ • m' u)) z :=
  have t := T.d2_avg_le (auto_marked h σ) (auto_marked h' τ) 0 z
  by
    rw [T.avg_aut h,T.avg_aut h'] at t
    simpa only [Flag.norm_aut] using (Flag.abs_norm_sub_le _ _).trans t

def centering (P : Coefs 101) (n : ℕ) (z : Z) :=
  R.gate (P.gate 0 n (T.galois z)⁻¹)

theorem centered (P : Coefs 101) (N n : ℕ) (f : Z → ℝ)
    (z : Z) (ω : PrimePlace L) :
    centering (R := R) T P n z • weighed c P T.galois N n f (relative T z ω) =
      f (relative T z ω) • c.mark N n (P.form 0 (T.galois (T.θ ω))) 0 :=
  by
    simp only [centering, weighed, relative,raw,map_mul,map_inv]
    simpa only [map_inv] using recenter c P (f (T.θ ω * z⁻¹)) N n (T.galois (T.θ ω)) (T.galois z)

theorem cal_flow [Averaging L] (h : Step T.galois M f)
    {N n : ℕ} (p : 0 < N) (hs : N + M.slack ≤ n) (ht : N + (adjusted M).slack ≤ n)
    (big : log 101 + 1 < √n) {z : Z} (hz : z ∈ unitBand Z (√n)) :
    |‖T.avg (weighed c M T.galois N n f) 0 z‖ -
      ‖T.avg (weighed c (adjusted M) T.galois N n f) 0 z‖| ≤
        T.total f z * calError c N n :=
  let τ (P) := centering (R := R) T P n z
  have cmp := compare_avatars T (weighed_marked c M _ h p hs)
    (weighed_marked c (adjusted M) _ h p ht) (τ M) (τ (adjusted M)) z
  cmp.trans <| compare_load T z h (fun _ => d2_nonneg ..) <|
    (ae_frob T).mono fun ω frob => by
      dsimp only [τ]
      rw [show T.θ ω * z⁻¹ = relative T z ω from rfl, centered, centered, d2_smul _ _ (h.pos _)]
      by_cases q : f (relative T z ω) = 0
      · simp [q]
      have a := h.support _ q
      rw [relative_pos] at a
      have u := abs_le.mp a
      have t : log 101 < log ω.1 := by linarith [hz.1]
      have neq : (ω.1 : ℕ) ≠ 101 := by intro e; rw [e] at t; exact t.false
      exact mul_le_mul_of_nonneg_left
        ((mark_carry c M p hs ht ω.1.property neq frob).trans
          (cal_bound c ω.1.property.pos (by linarith [hz.2]))) (h.pos _)

end OrdinaryGeometry.Cosets
end
end

/- BandComparison -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open OrdinaryReduction
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z)

def power (m : Z → L.SubspaceFlag) (z : Z) := ‖T.avg m 0 z‖ ^ 2

def Below {I : Type} (l : Filter I) (a : ℝ) (f : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, a ≤ f i + ε

theorem band_comparison {ξ ψ : ℕ → ℝ} {a : ℝ} {b : ℕ → ℝ} {E : ℕ → Z → ℝ}
    (cal : Tendsto (fun u => E u.1 u.2 - b u.1) (onBands Z ψ) (𝓝 0))
    (late : Tendsto (fun u => E u.1 u.2 - b u.1) (onBands Z ξ) (𝓝 0))
    (low : Below (onBands Z ψ) a (fun u => E u.1 u.2)) :
    Below (onBands Z ξ) a (fun u => E u.1 u.2) :=
  fun ε p =>
    have q : 0 < ε/3 := by positivity
    have e : ∀ᶠ n in atTop, a ≤ b n + 2*(ε/3) :=
      (band_nonempty Z ψ ((low _ q).and (cal.eventually_lt_const q))).mono
        fun n h =>
          let ⟨z,h₁,h₂⟩ := h
          by dsimp only at h₁ h₂; linarith
    (((typical_fst _).eventually e).and
      (late.eventually_const_lt (neg_neg_of_pos q))).mono fun _ h => by
        linarith [h.1,h.2]

variable [Values T]

set_option maxHeartbeats 600000 in
theorem compare_power {ξ ψ : ℕ → ℝ} {a : ℝ} {J : ℕ → ℕ} {H : ℕ → Subgroup GalQ}
    {m : ℕ → Z → L.SubspaceFlag} (grow : Tendsto J atTop atTop)
    (fine : ∀ᶠ i in atTop, T.Fine (J i) (H i) (m i))
    (far : ∀ᶠ i in atTop, log (J i) ^ 2 ≤ ξ i)
    (ref : ∀ᶠ i in atTop, log (J i) ^ 2 ≤ ψ i)
    (int : ∀ y : ℕ → ℝ, Tendsto y atTop atTop →
      ∀ᶠ i in atTop, Integrable (power T (m i)) (bandMeasure Z y i))
    (recede : Tendsto ξ atTop atTop) (move : Tendsto ψ atTop atTop)
    (low : Below (onBands Z ψ) a (fun u => power T (m u.1) u.2)) :
    Below (onBands Z ξ) a (fun u => power T (m u.1) u.2) :=
  let ⟨e,small,t⟩ := Values.norm (T := T)
  have cmp : ∀ᶠ i in atTop, ∃ b : ℝ, ∀ y : ℝ, log (J i)^2 ≤ y →
      ∫ z in unitBand Z y, |power T (m i) z - b| ≤ e (J i) :=
    ((grow.eventually t).and fine).mono fun _ h =>
      let ⟨b,hb⟩ := h.1 _ _ h.2
      ⟨b,hb 0⟩
  let b (i : ℕ) := Classical.epsilon (fun v : ℝ => ∀ y : ℝ, log (J i)^2 ≤ y →
    ∫ z in unitBand Z y, |power T (m i) z - v| ≤ e (J i))
  have ok (y : ℕ → ℝ) (ly : Tendsto y atTop atTop)
      (fy : ∀ᶠ i in atTop, log (J i)^2 ≤ y i) :
      Tendsto (fun u => power T (m u.1) u.2 - b u.1) (onBands Z y) (𝓝 0) :=
    typical_l1 (bandMeasure Z y) (f := fun i => power T (m i)) (a := b)
      ((int y ly).mono fun i h => (h.sub (integrable_const (b i))).abs)
      (fun _ p => ((cmp.and fy).and
        ((small.tendsto.comp grow).eventually_lt_const p)).mono fun _ h =>
          (Classical.epsilon_spec h.1.1 _ h.1.2).trans h.2.le)
  band_comparison (E := fun i => power T (m i)) (b := b) (ok ψ move ref) (ok ξ recede far) low

end OrdinaryGeometry.Cosets
end
end

/- PowerInt -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

open OrdinaryReduction
variable [Averaging L]

theorem avg_measurable {m : Z → L.SubspaceFlag} (h : Marked m) :
    SqMeasurable (T.avg m 0) :=
  T.sqMeasurable_avg (m := fun _ : Z => m) (t := fun _ => 0) (z := id)
    (h.measurable.comp measurable_snd) (fun _ => h) measurable_const measurable_id

theorem power_int {ξ : ℕ → ℝ}
    {m : ℕ → Z → L.SubspaceFlag} {B : ℝ}
    (hm : ∀ᶠ i in atTop, Marked (m i))
    (bound : ∀ᶠ i in atTop, ∀ z ∈ unitBand Z (ξ i), ‖T.avg (m i) 0 z‖ ≤ B) :
    ∀ᶠ i in atTop, Integrable (power T (m i)) (bandMeasure Z ξ i) :=
  (hm.and bound).mono fun i e =>
    have meas : Measurable (power T (m i)) := (avg_measurable T e.1).norm.pow_const _
    Integrable.of_bound meas.aestronglyMeasurable (B^2) <|
      (ae_restrict_mem (s := unitBand Z (ξ i)) (μ := volume)
        (measurableSet_Ico.preimage Z.continuous_pos.measurable)).mono fun z hz => by
          rw [Real.norm_eq_abs,power,abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (Flag.norm_nonneg _) (e.2 z hz) _

theorem power_step_int (h : Step T.galois M f)
    {N n : ℕ → ℕ} (p : Tendsto N atTop atTop) (grow : Tendsto n atTop atTop)
    (hn : ∀ i, 10*N i ≤ n i) (ξ : ℕ → ℝ) (lim : Tendsto ξ atTop atTop) :
    ∀ᶠ i in atTop, Integrable (power T (weighed c (adjusted M) T.galois (N i) (n i) f))
      (bandMeasure Z ξ i) :=
  have t := T.tendsto_total h.confined h.cont
  have b := uniform_band Z ξ lim (t.eventually_lt_const (lt_add_one _))
  have ok := (p.eventually (eventually_gt_atTop 0)).and
    (grow.eventually (adjusted M).eventually_slack)
  power_int T
    (ok.mono fun i e => weighed_marked _ _ _ h e.1 (e.2 _ (hn i)))
    ((ok.and b).mono fun i e z hz =>
      (norm_le_total T c (adjusted M) h e.1.1 (e.1.2 _ (hn i)) z).trans (e.2 z hz).le)

end OrdinaryGeometry.Cosets
end
end

/- FlowTime -/
section
open GaussianFoundations GaussianFoundations.SlidingFunctions
open Filter Real
open scoped Topology
noncomputable section
namespace OrdinaryReduction.Grid

theorem cal_high {Z : Flow} {n : ℕ} (p : 0 < n) {z : Z}
    (hz : z ∈ unitBand Z (√n)) : High n (Z.pos z) :=
  have t : (n : ℝ)^(1/4 : ℝ) ≤ √n :=
    by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr p) (by norm_num)
  t.trans hz.1

theorem cal_far : ∀ᶠ n : ℕ in atTop, log ((n^2 : ℕ) : ℝ) ^ 2 ≤ √n :=
  have b := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1/2 by norm_num)).def
    (show (0 : ℝ) < 1/4 by norm_num)
  (tendsto_natCast_atTop_atTop.eventually b).mono fun n e => by
    simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (log (n : ℝ))),
      ← Real.sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] at e
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith

theorem scale_grow {N : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    {K : ℕ} (big : 10 ≤ K) :
    Tendsto (fun i => K*N i) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by omega)) grow

theorem square_grow {n : ℕ → ℕ} (grow : Tendsto n atTop atTop) :
    Tendsto (fun i => n i ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp grow

theorem cal_grow {n : ℕ → ℕ} (grow : Tendsto n atTop atTop) :
    Tendsto (fun i => √(n i)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)

end OrdinaryReduction.Grid
end
end

/- Below -/
section
open Filter Real
open scoped Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {I : Type} {l : Filter I} {f g : I → ℝ} {a b : ℝ}

namespace Below

theorem square (h : Below l a f) (p : 0 ≤ a) : Below l (a^2) (fun u => f u ^ 2) :=
  fun ε q =>
    let δ := ε / (2*a+1)
    have d : 0 < δ := by unfold δ; positivity
    have t : δ * (2*a+1) = ε := div_mul_cancel₀ _ (by positivity)
    (h _ d).mono fun u e => by
      nlinarith [sq_nonneg (a-f u),mul_le_mul_of_nonneg_left e p]

theorem of_limit (h : Tendsto f l (𝓝 a)) : Below l a f :=
  fun _ p => (h.eventually_const_lt (sub_lt_self _ p)).mono fun _ e =>
    (sub_lt_iff_lt_add.mp e).le

theorem squeeze (h : Below l a f) (t : Tendsto g l (𝓝 a)) (le : f ≤ᶠ[l] g) :
    Tendsto f l (𝓝 a) :=
  Metric.tendsto_nhds.mpr fun ε p =>
    (((h _ (half_pos p)).and le).and
      (t.eventually_lt_const (lt_add_of_pos_right _ p))).mono fun u e => by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [e.1.1, e.1.2, e.2]

theorem sub_small (h : Below l a f) (small : Tendsto g l (𝓝 0)) :
    Below l a (fun u => f u - g u) :=
  fun ε p => ((h _ (half_pos p)).and
    (small.eventually_lt_const (half_pos p))).mono fun _ e => by linarith [e.1,e.2]

theorem add (h : Below l a f) (k : Below l b g) : Below l (a+b) (fun u => f u+g u) :=
  fun _ p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ e =>
    (add_le_add e.1 e.2).trans_eq (by ring)

theorem sum {J : Type} (s : Finset J) {A : J → ℝ} {F : J → I → ℝ}
    (h : ∀ j ∈ s, Below l (A j) (F j)) :
    Below l (∑ j ∈ s, A j) (fun u => ∑ j ∈ s, F j u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (of_limit (l := l) (a := 0) (f := fun _ => 0) tendsto_const_nhds)
  | @insert j s hj ih =>
      have t := (h j (Finset.mem_insert_self _ _)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert hj] using t

end Below
end OrdinaryGeometry.Cosets
end
end

/- SelectTypical -/
section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
noncomputable section
namespace OrdinaryReduction

variable {X : Type} [MeasurableSpace X] {μ : ℕ → Measure X} [∀ n, IsFiniteMeasure (μ n)]

theorem typical_exists {P : ℕ × X → Prop} (h : ∀ᶠ u in typical μ, P u)
    {A : ℕ → Set X} {δ : ℝ} (p : 0 < δ)
    (pos : ∀ᶠ n in atTop, δ ≤ (μ n).real (A n)) :
    ∀ᶠ n in atTop, ∃ z ∈ A n, P (n,z) :=
  (((typical_eventually μ).mp h _ (half_pos p)).and pos).mono fun n e =>
    Classical.byContradiction fun no =>
      have incl : A n ⊆ {x | ¬ P (n,x)} := fun z hz hp => no ⟨z,hz,hp⟩
      (half_lt_self p).not_ge (e.2.trans ((measureReal_mono incl).trans e.1))

omit [MeasurableSpace X] in
theorem approx_best [Nonempty X] (S : Set X) (f : X → ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ z, ∀ x ∈ S, z ∈ S ∧ |f z| < |f x| + ε :=
  if h : S.Nonempty then
    let V := (fun z => |f z|) '' S
    have low : BddBelow V := ⟨0,fun _ e => e.elim fun _ e => e.2 ▸ abs_nonneg _⟩
    have t : ∃ v ∈ V, v < sInf V + ε :=
      Classical.byContradiction fun no =>
        (lt_add_of_pos_right (sInf V) p).not_ge
          (le_csInf (h.image _) fun v m => le_of_not_gt fun q => no ⟨v,m,q⟩)
    let ⟨_,⟨z,hz,e⟩,q⟩ := t
    ⟨z,fun x hx => ⟨hz, e.trans_lt
      (q.trans_le (add_le_add (csInf_le low ⟨x,hx,rfl⟩) le_rfl))⟩⟩
  else
    ⟨Classical.arbitrary X, fun x hx => (h ⟨x,hx⟩).elim⟩

theorem select_typical [Nonempty X] {P : ℕ × X → Prop} (h : ∀ᶠ u in typical μ, P u)
    {A : ℕ → Set X} {δ : ℝ} (p : 0 < δ)
    (pos : ∀ᶠ n in atTop, δ ≤ (μ n).real (A n))
    {f : ℕ × X → ℝ} (lim : Tendsto f (typical μ) (𝓝 0)) :
    ∃ z : ℕ → X, (∀ᶠ n in atTop, z n ∈ A n ∧ P (n,z n)) ∧
      Tendsto (fun n => f (n,z n)) atTop (𝓝 0) :=
  let S (n) := {x | x ∈ A n ∧ P (n,x)}
  have ex (n : ℕ) := approx_best (S n) (fun x => f (n,x))
    (show 0 < ((n : ℝ)+1)⁻¹ by positivity)
  let z (n) := (ex n).choose
  have move : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  ⟨z, (typical_exists h p pos).mono fun n e =>
      let ⟨x,a,b⟩ := e
      ((ex n).choose_spec x ⟨a,b⟩).1,
    Metric.tendsto_nhds.mpr fun ε q =>
      have e := typical_exists (h.and (Metric.tendsto_nhds.mp lim _ (half_pos q))) p pos
      (e.and (move.eventually_lt_const (half_pos q))).mono fun n t =>
        let ⟨x,a,b,c⟩ := t.1
        have d : |f (n,x)| < ε/2 := by simpa [Real.dist_eq] using c
        have r : |f (n,z n)| < ε :=
          (((ex n).choose_spec x ⟨a,b⟩).2.trans (add_lt_add d t.2)).trans_eq (add_halves ε)
        by simpa [Real.dist_eq] using r⟩

end OrdinaryReduction
end
end

/- WeakFlow -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

open OrdinaryReduction OrdinaryReduction.Grid

def ZeroShift (M : Coefs 101) : Prop :=
  ∀ B K : ℝ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N →
    ∀ A : Style M Z, A.Fits B N → A.shift = 0 →
      ∀ t z, High n (Z.pos z) → T.load A z / √M.s - ε ≤ ‖T.narrow c N n A t z‖

variable [Averaging L] {K : ℕ} {N : ℕ → ℕ}

theorem below_calibrated (zero : ZeroShift T c M) (h : Step T.galois M f)
    (big : 10 ≤ K) (grow : Tendsto N atTop atTop) :
    Below (onBands Z (fun i => √((K*N i : ℕ) : ℝ))) ((∫ z, f z) / √M.s)
      (fun u => ‖T.avg (weighed c (adjusted M) T.galois (N u.1) (K*N u.1) f) 0 u.2‖) :=
  let n (i) := K*N i
  let ψ (i) := √(n i)
  let F := onBands Z ψ
  let s := (∫ z, f z)
  have late : Tendsto n atTop atTop := scale_grow grow big
  have pf : Tendsto Prod.fst F atTop := typical_fst _
  have ng := grow.comp pf
  have lg := late.comp pf
  have t : Tendsto (fun u : ℕ × Z => T.total f u.2) F (𝓝 s) :=
    (T.tendsto_total h.confined h.cont).comp (band_recedes Z ψ (cal_grow late))
  have small : Tendsto (fun u : ℕ × Z => T.total f u.2 * calError c (N u.1) (n u.1))
      F (𝓝 0) := by simpa [n] using t.mul ((cal_tiny c K).comp ng)
  let ⟨B,_,fit⟩ := h.fits M
  fun ε p => by
    have q : 0 < ε/3 := by positivity
    have w := zero B K _ q
    filter_upwards [eventually_band Z ψ,ng.eventually w,ng.eventually_gt_atTop 0,
      lg.eventually M.eventually_slack,lg.eventually (adjusted M).eventually_slack,
      ((cal_grow late).comp pf).eventually_gt_atTop (log 101+1), lg.eventually_gt_atTop 0,
      small.eventually_lt_const q, (t.div_const (√M.s)).eventually_const_lt
        (sub_lt_self _ q)] with u hz v pv hs ht large pos err mass
    have kn : 10*N u.1 ≤ n u.1 := Nat.mul_le_mul_right _ big
    have load : T.total f u.2 / √M.s - ε/3 ≤
        ‖T.avg (weighed c M T.galois (N u.1) (n u.1) f) 0 u.2‖ :=
      v (n u.1) kn (by simp [n])
        _ (fit _ pv) rfl 0 _ (cal_high pos hz)
    have cmp := le_of_abs_le (cal_flow T c h pv (hs _ kn) (ht _ kn) large hz)
    dsimp only [s, n, Function.comp_apply] at err mass load cmp ⊢
    linarith

end OrdinaryGeometry.Cosets
end
end

/- Saturation -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

open OrdinaryReduction OrdinaryReduction.Grid

def Saturation (M : Coefs 101) (N n : ℕ → ℕ) (ξ : ℕ → ℝ) : Prop :=
  ∀ (f : Z → ℝ), Step T.galois M f →
    Below (onBands Z ξ) ((∫ z, f z)^2 / M.s)
      (fun u => power T (weighed c (adjusted M) T.galois (N u.1) (n u.1) f) u.2)

variable [Averaging L] {K : ℕ} {N n : ℕ → ℕ} {ξ : ℕ → ℝ}

theorem saturation [Values T] (zero : ZeroShift T c M) (big : 10 ≤ K)
    (grow : Tendsto N atTop atTop) (late : Tendsto ξ atTop atTop)
    (far : ∀ᶠ i in atTop, log (((K*N i)^2 : ℕ) : ℝ) ^ 2 ≤ ξ i) :
    Saturation T c M N (fun i => K*N i) ξ :=
  let n (i) := K*N i
  have gn := scale_grow grow big
  have le (i) : 10*N i ≤ n i := Nat.mul_le_mul_right _ big
  fun f h =>
    let m (i) := weighed c (adjusted M) T.galois (N i) (n i) f
    have low := (below_calibrated T c zero h big grow).square
      (div_nonneg (integral_nonneg h.pos) (sqrt_nonneg _))
    have fin : ∀ᶠ i in atTop, T.Fine (n i ^ 2) ((adjusted M).level (n i)) (m i) :=
      ((gn.eventually (h.fine T c)).and (grow.eventually_gt_atTop 0)).mono fun i d =>
        d.1 _ d.2 (le i)
    by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at low
      exact compare_power T (m := m) (square_grow gn) fin far (gn.eventually cal_far)
        (power_step_int T c h grow gn le) late (cal_grow gn) low

namespace MainFrame
open OrdinaryGeometry.Frames

variable {H : Subgroup GalQ} {d : ℕ} (A : Partition (H : Set GalQ) (rowMap M) d)
    (a : A.choices)

theorem power_limit (h : RegularSystem H M)
    (sat : Saturation T c M N n ξ) (grow : Tendsto N atTop atTop)
    (le : ∀ i, 10*N i ≤ n i) (late : Tendsto ξ atTop atTop) :
    Tendsto (fun u => ‖output A a T c (N u.1) (n u.1) u.2‖ ^ 2)
      (onBands Z ξ) (𝓝 (M.s : ℝ)) :=
  have t := sat _ (strength_step T.galois A a h)
  have g : Tendsto (fun u => N u.1) (onBands Z ξ) atTop := grow.comp (typical_fst _)
  have b := (limit_ceiling A a T c h g (band_recedes Z ξ late)).pow 2
  have dim : (M.s : ℝ) ≠ 0 := by exact_mod_cast h.dim_pos.ne'
  by
    rw [strength_integral T.galois A a T.surjective, sq, mul_div_cancel_right₀ _ dim] at t
    rw [Real.sq_sqrt (by positivity)] at b
    exact t.squeeze b ((g.eventually (upper A a T c h)).mono fun u hz =>
      pow_le_pow_left₀ (Flag.norm_nonneg _) (hz _ (le u.1) u.2) _)

end MainFrame
end OrdinaryGeometry.Cosets
end
end

/- Pieces -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

namespace Step

theorem integrable (h : Step γ M f) : Integrable f :=
  letI : IsFiniteMeasure (volume.restrict (strip Z 2 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, strip_volume]; exact ENNReal.ofReal_lt_top⟩
  have t : Function.support f ⊆ strip Z 2 0 := fun z e => by
    simpa [strip] using (h.support z e).trans_lt (by norm_num : (1 : ℝ) < 2)
  (integrableOn_iff_integrable_of_support_subset t).mp h.bound.integrable

theorem cut_mass (h : Step γ M f) {B : ℝ} (b : ∀ z, f z ≤ B) (a : ℝ)
    {r : ℝ} (p : 0 < r) :
    ∫ z, (Z.pos ⁻¹' Ico a (a+r)).indicator f z ≤ r * B :=
  have m : MeasurableSet (Z.pos ⁻¹' Ico a (a+r)) :=
    measurableSet_Ico.preimage Z.measurable_pos
  have fin : volume (Z.pos ⁻¹' Ico a (a+r)) ≠ ∞ :=
    by rw [Z.volume_preimage_pos measurableSet_Ico,Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have const : IntegrableOn (fun _ => B) (Z.pos ⁻¹' Ico a (a+r)) :=
    integrableOn_const fin
  by
    rw [integral_indicator m]
    refine (integral_mono h.integrable.integrableOn const b).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,Measure.real,Z.volume_preimage_pos measurableSet_Ico,
      Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal p.le]

theorem pieces (h : Step γ M f) {δ : ℝ} (p : 0 < δ) :
    ∃ (J : ℕ) (A : ℕ → Set Z), (∀ i, StableSet γ M (A i)) ∧
      (∀ i, ∫ z, (A i).indicator f z ≤ δ) ∧
      (∀ z, f z ≠ 0 → ∃! i, i ∈ Finset.range J ∧ z ∈ A i) :=
  let ⟨B,hB⟩ := h.bound.bounded
  have b : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  let r := δ / (B+1)
  have q : 0 < r := div_pos p (by positivity)
  have t : r * B ≤ δ := by
    have e : r * (B+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  let a (i : ℕ) := (i : ℝ)*r-1
  let A (i) := Z.pos ⁻¹' Ico (a i) (a i+r)
  let J := ⌊2/r⌋₊+1
  ⟨J,A,fun i => StableSet.segment _ _,
    fun _ => (h.cut_mass (fun z => le_of_abs_le (hB z)) _ q).trans t,
    fun z nz =>
      let x := (Z.pos z + 1)/r
      have u := abs_le.mp (h.support z nz)
      have xn : 0 ≤ x := div_nonneg (by linarith) q.le
      have lo : (⌊x⌋₊ : ℝ) * r ≤ Z.pos z + 1 := (le_div_iff₀ q).mp (Nat.floor_le xn)
      have hi : Z.pos z + 1 < ((⌊x⌋₊ : ℝ)+1)*r :=
        (div_lt_iff₀ q).mp (Nat.lt_floor_add_one x)
      have mem : ⌊x⌋₊ ∈ Finset.range J :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
          (div_le_div_of_nonneg_right (by linarith : Z.pos z + 1 ≤ 2) q.le)))
      ⟨⌊x⌋₊,⟨mem,show a _ ≤ Z.pos z by unfold a; linarith,
         show Z.pos z < a _ + r by unfold a; linarith⟩,
        fun i e =>
          have d : (i : ℝ)*r - 1 ≤ Z.pos z ∧ Z.pos z < (i : ℝ)*r - 1 + r := e.2
          (Nat.floor_eq_iff xn |>.mpr
            ⟨(le_div_iff₀ q).mpr (by linarith),(div_lt_iff₀ q).mpr (by linarith)⟩).symm⟩⟩

end Step
end OrdinaryGeometry.Cosets
end
end

/- Reply -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

variable (P : Coefs 101) {N n : ℕ}

def order (z : Z) (ω : PrimePlace L) := D.thick 1 (Z.pos z - 0 - log ω.1) ω

def reply (N n : ℕ) (f : Z → ℝ) (z : Z) (Y : L.SubspaceFlag) (ω : PrimePlace L) :=
  response ω.2 (order (D := D) z ω) (weighed c P T.galois N n f (relative T z ω)) Y

def gainAt (N n : ℕ) (f : Z → ℝ) (z : Z) (Y : L.SubspaceFlag) :=
  ∫ ω, reply T c P N n f z Y ω ∂weights D

theorem reply_zero {z : Z} {ω : PrimePlace L} (Y : L.SubspaceFlag)
    (e : f (relative T z ω) = 0) : reply T c P N n f z Y ω = 0 :=
  by simp [reply,weighed,e]

theorem reply_int (h : Step T.galois M f) (p : 0 < N) (hs : N + P.slack ≤ n)
    (z : Z) (Y : L.SubspaceFlag) : Integrable (reply T c P N n f z Y) (weights D) :=
  have m := weighed_marked c P T.galois h p hs
  have b := m.toBddFlags.comp (relative_meas T z)
  have a : Measurable (order (D := D) z) := measurable_from_prod_countable_right fun p =>
      (Places.measurable_order (D.div p)).const_mul (1 * log p * exp (Z.pos z - 0 - log p))
  local_integrable T z (b.response (.const Y) measurable_snd a)
    (fun _ nz => h.support _ (mt (reply_zero T c P Y) nz))

theorem gain_disjoint (h : Step T.galois M f) (k : Step T.galois M g)
    (d : ∀ z, f z = 0 ∨ g z = 0) (p : 0 < N) (hs : N + P.slack ≤ n)
    (z : Z) (Y : L.SubspaceFlag) :
    gainAt T c P N n (f+g) z Y = gainAt T c P N n f z Y + gainAt T c P N n g z Y :=
  by
    unfold gainAt
    rw [← integral_add (reply_int T c P h p hs z Y) (reply_int T c P k p hs z Y)]
    exact integral_congr_ae (.of_forall fun ω =>
      (d (relative T z ω)).elim
        (fun e => by simp [reply,weighed,e]) (fun e => by simp [reply,weighed,e]))

theorem gain_cut (z : Z) (Y : L.SubspaceFlag) {A : Set Z} (h : MeasurableSet A) :
    gainAt T c P N n (A.indicator f) z Y =
      ∫ ω in relative T z ⁻¹' A, reply T c P N n f z Y ω ∂weights D := by
  rw [gainAt,← integral_indicator (h.preimage (relative_meas T z))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  by_cases e : relative T z ω ∈ A <;> simp [reply,weighed,e]

end OrdinaryGeometry.Cosets
end
end

/- Variation -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

variable {N n : ℕ}

def aggregate (M : Coefs 101) (N n : ℕ) (f : Z → ℝ) (z : Z) :=
  T.avg (weighed c (adjusted M) T.galois N n f) 0 z

def energy (M : Coefs 101) (N n : ℕ) (f : Z → ℝ) (z : Z) :=
  ‖aggregate T c M N n f z‖ ^ 2

def payoff (M : Coefs 101) (N n : ℕ) (f g : Z → ℝ) (z : Z) :=
  gainAt T c (adjusted M) N n g z (aggregate T c M N n f z)

def costHeight (M : Coefs 101) (N n : ℕ) (f : Z → ℝ) (z : Z) :=
  (aggregate T c M N n f z).height.toReal / exp (Z.pos z - 0)

variable [Averaging L]

theorem power_variation (h : Step T.galois M f) (k : Step T.galois M g)
    {w : Z → ℝ} (a : Step T.galois M w) (bd : ∀ z, |f z - g z| ≤ w z)
    (p : 0 < N) (hs : N + (adjusted M).slack ≤ n) (z : Z) :
    energy T c M N n g z - energy T c M N n f z -
      2 * (payoff T c M N n f g z - payoff T c M N n f f z) ≤ T.total w z ^ 2 :=
  let m := weighed c (adjusted M) T.galois N n
  let d (u : Z) := d2 (m f u) (m g u)
  have e (u : Z) : d u ≤ w u :=
    (d2_smul_smul _ (h.pos u) (k.pos u)).trans_le
      ((mul_le_of_le_one_right (abs_nonneg _) (raw_norm c (adjusted M) T.galois N n u)).trans
        (bd u))
  have pos : 0 ≤ T.total d z := integral_nonneg fun _ => d2_nonneg _ _
  have bound : T.total d z ≤ T.total w z :=
    integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg _ _)
      (integrable_step T a z) (.of_forall fun _ => e _)
  have u := T.avg_rise (weighed_marked c (adjusted M) T.galois h p hs)
    (weighed_marked c (adjusted M) T.galois k p hs) 0 z
  u.2.trans (pow_le_pow_left₀ pos bound _)

theorem payoff_self (h : Step T.galois M f)
    (p : 0 < N) (hs : N + (adjusted M).slack ≤ n) (z : Z) :
    payoff T c M N n f f z = energy T c M N n f z + costHeight T c M N n f z :=
  T.resp_avg (weighed_marked c (adjusted M) T.galois h p hs) 0 z

theorem insertion (h : Step T.galois M f) (k : Step T.galois M g)
    (d : ∀ z, f z = 0 ∨ g z = 0)
    (p : 0 < N) (hs : N + (adjusted M).slack ≤ n) (z : Z) :
    energy T c M N n (f+g) z - energy T c M N n f z -
      2 * payoff T c M N n f g z ≤ T.total g z ^ 2 :=
  have t := power_variation T c h (h.add k) k
    (fun z => by simp [abs_of_nonneg (k.pos z)]) p hs z
  have eqWitness : payoff T c M N n f (f+g) z =
      payoff T c M N n f f z + payoff T c M N n f g z :=
    gain_disjoint T c (adjusted M) h k d p hs _ _
  by rwa [eqWitness,add_sub_cancel_left] at t

theorem deletion (h : Step T.galois M f) {A : Set Z} (a : StableSet T.galois M A)
    (p : 0 < N) (hs : N + (adjusted M).slack ≤ n) (z : Z) :
    energy T c M N n (Aᶜ.indicator f) z - energy T c M N n f z +
      2 * payoff T c M N n f (A.indicator f) z ≤ T.total (A.indicator f) z ^ 2 :=
  have t := power_variation T c h (a.compl.cut h) (a.cut h)
    (fun z => by by_cases u : z ∈ A <;> simp [u, abs_of_nonneg (h.pos z)]) p hs z
  have eqWitness : payoff T c M N n f (A.indicator f + Aᶜ.indicator f) z =
      payoff T c M N n f (A.indicator f) z + payoff T c M N n f (Aᶜ.indicator f) z :=
    gain_disjoint T c (adjusted M) (a.cut h) (a.compl.cut h)
      (fun z => by by_cases u : z ∈ A <;> simp [u]) p hs _ _
  have cut : A.indicator f + Aᶜ.indicator f = f :=
    funext fun z => by by_cases u : z ∈ A <;> simp [u]
  by rw [cut] at eqWitness; linarith

end OrdinaryGeometry.Cosets
end
end

/- Slices -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

structure Slices (γ : Z →ₜ* GalQ) (M : Coefs 101) (f : Z → ℝ) (δ : ℝ) where
  J : ℕ
  A : ℕ → Set Z
  stable : ∀ i, StableSet γ M (A i)
  small : ∀ i, ∫ z, (A i).indicator f z ≤ δ
  unique : ∀ z, f z ≠ 0 → ∃! i, i ∈ Finset.range J ∧ z ∈ A i

theorem Step.slices (h : Step γ M f) {δ : ℝ} (p : 0 < δ) :
    Nonempty (Slices γ M f δ) :=
  let ⟨J,A,b,m,e⟩ := h.pieces p
  ⟨J,A,b,m,e⟩

namespace Slices

variable {δ : ℝ} (s : Slices γ M f δ)
def piece (i : ℕ) := (s.A i).indicator f
def mass (i : ℕ) := ∫ z, s.piece i z

theorem step (h : Step γ M f) (i : ℕ) : Step γ M (s.piece i) :=
  (s.stable i).cut h

theorem sum_indicator {X : Type} (x : X → Z) (F : X → ℝ)
    (v : ∀ t, f (x t) = 0 → F t = 0) (t : X) :
    ∑ i ∈ Finset.range s.J, (x ⁻¹' s.A i).indicator F t = F t := by
  by_cases e : f (x t) = 0
  · simp [Set.indicator,v t e]
  · obtain ⟨i,⟨a,b⟩,c⟩ := s.unique _ e
    rw [Finset.sum_eq_single_of_mem (f := fun j => (x ⁻¹' s.A j).indicator F t) i a (fun j hj hji =>
      indicator_of_notMem (show t ∉ x ⁻¹' s.A j from fun m => hji (c j ⟨hj,m⟩)) F)]
    exact indicator_of_mem (show t ∈ x ⁻¹' s.A i from b) F

theorem mass_pos (h : Step γ M f) (i : ℕ) : 0 ≤ s.mass i :=
  integral_nonneg (s.step h i).pos

theorem mass_sum (h : Step γ M f) :
    ∑ i ∈ Finset.range s.J, s.mass i = ∫ z, f z :=
  (integral_finsetSum (Finset.range s.J) (f := s.piece)
    (fun i _ => (s.step h i).integrable)).symm.trans
      (integral_congr_ae (.of_forall (s.sum_indicator id f (fun _ => id))))

theorem mass_compl (h : Step γ M f) (i : ℕ) :
    ∫ z, (s.A i)ᶜ.indicator f z = (∫ z, f z) - s.mass i :=
  eq_sub_iff_add_eq.mpr ((integral_add ((s.stable i).compl.cut h).integrable
      (s.step h i).integrable).symm.trans
    (integral_congr_ae (.of_forall fun z => by
      by_cases a : z ∈ s.A i <;> simp [piece,a])))

theorem mass_sq_sum (h : Step γ M f) :
    ∑ i ∈ Finset.range s.J, s.mass i ^ 2 ≤ δ * ∫ z, f z :=
  by
    rw [← s.mass_sum h,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (sq _).trans_le (mul_le_mul_of_nonneg_right (s.small i) (s.mass_pos h i))

theorem gain_sum (s : Slices T.galois M f δ) (P : Coefs 101) (h : Step T.galois M f) {N n : ℕ}
    (p : 0 < N) (hs : N + P.slack ≤ n) (z : Z) (Y : L.SubspaceFlag) :
    ∑ i ∈ Finset.range s.J, gainAt T c P N n (s.piece i) z Y = gainAt T c P N n f z Y :=
  let F := reply T c P N n f z Y
  let G (i : ℕ) := (relative T z ⁻¹' s.A i).indicator F
  have int (i) (_ : i ∈ Finset.range s.J) : Integrable (G i) (weights D) :=
    (reply_int T c P h p hs z Y).indicator ((s.stable i).meas.preimage (relative_meas T z))
  have eqWitness (i) : gainAt T c P N n (s.piece i) z Y = ∫ ω, G i ω ∂weights D :=
    (gain_cut T c P z Y (s.stable i).meas).trans
      (integral_indicator ((s.stable i).meas.preimage (relative_meas T z))).symm
  by
    simp only [eqWitness]
    rw [← integral_finsetSum _ int]
    exact integral_congr_ae (.of_forall (s.sum_indicator (relative T z) F
      (fun _ => reply_zero T c P Y)))

end Slices
end OrdinaryGeometry.Cosets
end
end

/- Balance -/
section
open Filter
open scoped Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {I : Type} {l : Filter I} {E v w F : I → ℝ} {a s m : ℝ}

theorem Below.rise (p : 0 < s) (h : Below l ((s+a)^2/s) E)
    (t : Tendsto v l (𝓝 s)) (k : Tendsto w l (𝓝 m))
    (ineq : ∀ᶠ i in l, E i - v i - 2*F i ≤ w i^2) :
    Below l (a - m^2) F :=
  have q : s + 2*a ≤ (s+a)^2/s := (le_div_iff₀ p).mpr (by nlinarith [sq_nonneg a])
  fun ε r =>
    (((h _ (half_pos r)).and (t.eventually_lt_const (lt_add_of_pos_right _ (half_pos r)))).and
      (((k.pow 2).eventually_lt_const (lt_add_of_pos_right _ (half_pos r))).and ineq)).mono
      fun u e => by linarith [e.1.1,e.1.2,e.2.1,e.2.2,sq_nonneg m]

theorem Below.arbitrary_loss (h : ∀ δ : ℝ, 0 < δ → Below l (a - δ*m) F) :
    Below l a F :=
  fun ε p =>
    let δ := ε / (2*(|m|+1))
    have q : 0 < δ := by unfold δ; positivity
    have e : δ*(2*(|m|+1)) = ε := div_mul_cancel₀ _ (by positivity)
    have small : δ*m ≤ ε/2 :=
      by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self m) q.le]
    (h _ q _ (half_pos p)).mono fun u t => by linarith

theorem Below.height (hv : Tendsto v l (𝓝 s))
    (he : Below l (-s) (fun i => -(v i + F i))) (pos : ∀ᶠ i in l, 0 ≤ F i) :
    Tendsto F l (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε q =>
    (((he _ (half_pos q)).and pos).and
      (hv.eventually_const_lt (sub_lt_self _ (half_pos q)))).mono fun i t =>
        by rw [Real.dist_eq,sub_zero,abs_of_nonneg t.1.2]; linarith [t.1.1,t.2]

end OrdinaryGeometry.Cosets
end
end

/- Optimal -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}

structure Optimal (T : Tower D Z) (c : Lead R) (M : Coefs 101)
    (N n : ℕ → ℕ) (ξ : ℕ → ℝ) (f : Z → ℝ) : Prop where
  step : Step T.galois M f
  dim : (0 : ℝ) < M.s
  mass : ∫ z, f z = (M.s : ℝ)
  grow : Tendsto N atTop atTop
  le : ∀ i, 10*N i ≤ n i
  late : Tendsto ξ atTop atTop
  optimal : Tendsto (fun u => energy T c M (N u.1) (n u.1) f u.2)
    (onBands Z ξ) (𝓝 (M.s : ℝ))
  sat : Saturation T c M N n ξ

namespace Optimal

variable [Averaging L]

theorem frame (h : RegularSystem H M)
    (A : Partition (H : Set GalQ) (rowMap M) d) (a : A.choices)
    (sat : Saturation T c M N n ξ) (grow : Tendsto N atTop atTop)
    (le : ∀ i, 10*N i ≤ n i) (late : Tendsto ξ atTop atTop) :
    Optimal T c M N n ξ (MainFrame.strength T.galois A a) :=
  ⟨MainFrame.strength_step _ A a h, by exact_mod_cast h.dim_pos,
    MainFrame.strength_integral _ A a T.surjective, grow,le,late,
    MainFrame.power_limit T c A a h sat grow le late,sat⟩

omit [Averaging L] in
theorem slack (o : Optimal T c M N n ξ f) :
    ∀ᶠ u in onBands Z ξ, 0 < N u.1 ∧ N u.1 + (adjusted M).slack ≤ n u.1 :=
  have t := (o.grow.comp (typical_fst (bandMeasure Z ξ)))
  ((t.eventually_gt_atTop 0).and (t.eventually_ge_atTop (adjusted M).slack)).mono
    fun u e =>
      have l := o.le u.1
      have b : (adjusted M).slack ≤ N u.1 := e.2
      ⟨e.1,by omega⟩

theorem total (o : Optimal T c M N n ξ f) (k : Step T.galois M g) :
    Tendsto (fun u => T.total g u.2) (onBands Z ξ) (𝓝 (∫ z, g z)) :=
  (T.tendsto_total k.confined k.cont).comp (band_recedes Z ξ o.late)

theorem add_one (o : Optimal T c M N n ξ f) (k : Step T.galois M g)
    (disj : ∀ z, f z = 0 ∨ g z = 0) :
    Below (onBands Z ξ) ((∫ z, g z) - (∫ z, g z)^2)
      (fun u => payoff T c M (N u.1) (n u.1) f g u.2) :=
  have e : (∫ z, (f+g) z) = (M.s : ℝ) + ∫ z, g z :=
    (integral_add o.step.integrable k.integrable).trans (congrArg (· + ∫ z, g z) o.mass)
  have low := o.sat _ (o.step.add k)
  by
    rw [e] at low
    exact Below.rise o.dim low o.optimal (o.total k) (o.slack.mono fun _ t =>
      insertion T c o.step k disj t.1 t.2 _)

theorem delete_one (o : Optimal T c M N n ξ f)
    {δ : ℝ} (s : Slices T.galois M f δ) (i : ℕ) :
    Below (onBands Z ξ) (-(s.mass i) - (s.mass i)^2)
      (fun u => -payoff T c M (N u.1) (n u.1) f (s.piece i) u.2) :=
  have low := o.sat _ ((s.stable i).compl.cut o.step)
  by
    rw [s.mass_compl o.step,o.mass,sub_eq_add_neg] at low
    exact Below.rise o.dim low o.optimal (o.total (s.step o.step i))
      (o.slack.mono fun _ t => by
        simpa only [mul_neg,sub_neg_eq_add,energy,power,aggregate,Slices.piece]
          using deletion T c o.step (s.stable i) t.1 t.2 _)

end Optimal
end OrdinaryGeometry.Cosets
end
end

/- Height -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}

namespace Optimal

variable [Averaging L]

theorem height (o : Optimal T c M N n ξ f) :
    Tendsto (fun u => costHeight T c M (N u.1) (n u.1) f u.2)
      (onBands Z ξ) (𝓝 0) :=
  Below.height o.optimal
    (Below.arbitrary_loss (m := (M.s : ℝ)) fun δ p =>
      let ⟨s⟩ := o.step.slices p
      have b := Below.sum (Finset.range s.J) (A := fun i => -(s.mass i) - (s.mass i)^2)
        (F := fun i (u : ℕ × Z) => -payoff T c M (N u.1) (n u.1) f (s.piece i) u.2)
        (fun i _ => o.delete_one s i)
      have small := s.mass_sq_sum o.step
      fun _ q => ((b _ q).and o.slack).mono fun u e => by
        have h := e.1
        dsimp only at h
        rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,s.mass_sum o.step,o.mass,
          Finset.sum_neg_distrib] at h
        have t : ∑ i ∈ Finset.range s.J, payoff T c M (N u.1) (n u.1) f (s.piece i) u.2 =
            energy T c M (N u.1) (n u.1) f u.2 + costHeight T c M (N u.1) (n u.1) f u.2 :=
          (s.gain_sum T c (adjusted M) o.step e.2.1 e.2.2 _ _).trans
            (payoff_self T c o.step e.2.1 e.2.2 _)
        rw [t] at h
        rw [o.mass] at small
        exact (sub_le_sub_left small _).trans h)
    (.of_forall fun _ => div_nonneg ENNReal.toReal_nonneg (exp_pos _).le)

theorem signed (o : Optimal T c M N n ξ f) (k : Step T.galois M g)
    (disj : ∀ z, f z = 0 ∨ g z = 0) :
    Below (onBands Z ξ) (∫ z, g z) (fun u => payoff T c M (N u.1) (n u.1) f g u.2) :=
  Below.arbitrary_loss (m := ∫ z, g z) fun _ p =>
    let ⟨s⟩ := k.slices p
    have d (i z) : f z = 0 ∨ s.piece i z = 0 :=
      (disj z).imp_right fun e => by simp [Slices.piece,Set.indicator,e]
    have b := Below.sum (Finset.range s.J) (A := fun i => s.mass i - (s.mass i)^2)
      (F := fun i (u : ℕ × Z) => payoff T c M (N u.1) (n u.1) f (s.piece i) u.2)
      (fun i _ => o.add_one (s.step k i) (d i))
    fun _ q => ((b _ q).and o.slack).mono fun u e => by
      have h := e.1
      dsimp only at h
      have t : ∑ i ∈ Finset.range s.J, payoff T c M (N u.1) (n u.1) f (s.piece i) u.2 =
          payoff T c M (N u.1) (n u.1) f g u.2 :=
        s.gain_sum T c (adjusted M) k e.2.1 e.2.2 _ _
      rw [Finset.sum_sub_distrib,s.mass_sum k,t] at h
      exact (sub_le_sub_left (s.mass_sq_sum k) _).trans h

end Optimal
end OrdinaryGeometry.Cosets
end
end

/- Charges -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)

def charges (z : Z) := Marks.weights 4 (Z.pos z - 2)

def channel (D : PrimeDivisors L Nat.Primes) (z : Z) := loads D (charges z)

def wide (z : Z) : Set (PrimePlace L) := {ω | log ω.1 ∈ Ico (Z.pos z-2) (Z.pos z-2+4)}

theorem wide_meas (z : Z) : MeasurableSet (wide (L := L) z) :=
  measurable_fst (MeasurableSet.of_discrete (s := {p : Nat.Primes |
    log p ∈ Ico (Z.pos z-2) (Z.pos z-2+4)}))

theorem window_spec (D : PrimeDivisors L Nat.Primes) (r t : ℝ) :
    window D r t = (weights D).restrict {ω | log ω.1 ∈ Ico t (t+r)} :=
  by
    have form (U : Set (PrimePlace L)) : weights D U =
        ∑' p : Nat.Primes, ENNReal.ofReal (log p / p) * placesOver D p {v | (p,v) ∈ U} := by
      simp [weights, Measure.sum_apply_of_countable,
        (measurableEmbedding_prodMk_left _).map_apply, preimage]
    ext S m
    rw [Measure.restrict_apply m, form, Integers.window_apply, tsum_eq_sum (s := primesIn r t)
      fun p h => by simp [-mem_Ico, mem_primesIn.not.1 h]]
    exact Finset.sum_congr rfl fun p h => by simp [-mem_Ico, mem_primesIn.1 h]

theorem channel_eq (D : PrimeDivisors L Nat.Primes) (z : Z) :
    channel D z = (weights D).restrict (wide z) :=
  by
    change loads D (Marks.weights 4 (Z.pos z - 2)) =
      (weights D).restrict {ω | log ω.1 ∈ Ico (Z.pos z-2) (Z.pos z-2+4)}
    rw [← window_spec]
    ext S
    rw [Integers.window_apply, loads, Marks.support_weights, Measure.finsetSum_apply]
    exact Finset.sum_congr rfl fun p h => by
      rw [Marks.weights_of_mem h, Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]
      rfl

instance channel_finite (D : PrimeDivisors L Nat.Primes) (z : Z) :
    IsFiniteMeasure (channel D z) :=
  inferInstanceAs (IsFiniteMeasure (loads D (charges z)))

theorem mem_wide {z : Z} {ω : PrimePlace L} (h : |Z.pos (relative T z ω)| ≤ 1) :
    ω ∈ wide z :=
  by
    rw [relative_pos] at h
    exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

theorem order_eq {z : Z} {ω : PrimePlace L} (e : ω ∈ wide z) :
    markOrder D (charges z) (exp (Z.pos z-0)) ω = order (D := D) z ω :=
  by
    have t : ω.1 ∈ primesIn 4 (Z.pos z-2) := mem_primesIn.mpr e
    rw [markOrder,charges,Marks.weights_of_mem t,order,PrimeDivisors.thick,
      exp_sub _ (log _),exp_log (prime_pos _)]
    ring

theorem order_pos (D : PrimeDivisors L Nat.Primes) (z : Z) :
    ∀ᵐ ω ∂weights D, 0 < order (D := D) z ω :=
  by
    rw [ae_iff]
    simp only [weights, Measure.sum_apply_of_countable, Measure.smul_apply,
      (measurableEmbedding_prodMk_left _).map_apply]
    exact ENNReal.tsum_eq_zero.mpr fun p =>
      mul_eq_zero_of_right _ (ae_iff.mp ((ae_order_pos D p).mono fun v e => by
        have h := log_prime_pos p
        exact mul_pos (mul_pos (mul_pos one_pos h) (exp_pos _)) e))

theorem to_channel (z : Z) {F : PrimePlace L → ℝ}
    (h : ∀ ω, F ω ≠ 0 → |Z.pos (relative T z ω)| ≤ 1) :
    ∫ ω, F ω ∂weights D = ∫ ω, F ω ∂channel D z :=
  by
    rw [channel_eq]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun ω hw => Classical.byContradiction fun e => hw (mem_wide T (h ω e)))).symm

end OrdinaryGeometry.Cosets
end
end

/- WeightedBessel -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open GaussianFoundations.Integers (PrimePlace)
open GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Motives.Averages (gain)
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Weighted

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
   {w : Nat.Primes →₀ ℝ} {s : ℝ} {m : PrimePlace L → L.SubspaceFlag}
   {κ : PrimePlace L → ℝ} {r : ℕ} {a e : ℝ}

structure Balanced (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ)
    (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) (κ : PrimePlace L → ℝ)
    (r : ℕ) (a e : ℝ) : Prop where
  loaded : Loaded w s m
  neutral : ∀ ω, (m ω).In (Neutral ·)
  bound : BddReal κ
  pos : ∀ ω, 0 ≤ κ ω
  le : ∀ ω, κ ω ≤ 1
  mass : ∫ ω, κ ω ∂loads D w = r*a
  stairs : ∃ (ρ : L.SubspaceFlag) (y : Fin r → L.SubspaceFlag)
      (U : Fin r → Set (PrimePlace L)),
    IsOrthogonalStaircase ρ y ∧ (∀ i, MeasurableSet (U i)) ∧
    (∀ i, ∫ ω in U i, κ ω ∂loads D w = a) ∧ (∀ ω, κ ω ≠ 0 → ∃ i, ω ∈ U i) ∧
    ∀ i, ∀ ω ∈ U i, d2 (ρ + m ω) (ρ + y i) ≤ e

def weighted (κ : PrimePlace L → ℝ) (m : PrimePlace L → L.SubspaceFlag)
    (ω : PrimePlace L) := κ ω • m ω

def point (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) (s : ℝ)
    (m : PrimePlace L → L.SubspaceFlag) (κ : PrimePlace L → ℝ) :=
  average D w s (weighted κ m)

def cap (r : ℕ) (e : ℝ) : ℝ := √r + e*r

namespace Balanced

theorem load (h : Balanced D w s m κ r a e) : Loaded w s (weighted κ m) :=
  h.loaded.of_marks (h.loaded.marks.smul h.bound)

variable [Averaging L]

theorem gain_upper (h : Balanced D w s m κ r a e) (pa : 0 < a)
    {Y : L.SubspaceFlag} (ht : Y.height ≠ ∞) :
    gain D w s (weighted κ m) Y ≤ (a * cap r e)*‖Y‖ + Y.height.toReal / s :=
  let ⟨ρ,y,U,st,meas,one,cover,near⟩ := h.stairs
  have t := Loaded.bessel h.loaded h.bound h.pos h.neutral st meas cover near ht
  have b : √(∑ i, (∫ ω in U i, κ ω ∂loads D w)^2) + e * (∫ ω, κ ω ∂loads D w)
      = a * cap r e := by
    simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h.mass,cap]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq pa.le]
    ring
  by rw [b] at t; exact t

theorem norm_upper (h : Balanced D w s m κ r a e) (pa : 0 < a)
    (pe : 0 ≤ e) : ‖point D w s m κ‖ ≤ a * cap r e :=
  have t := gain_average D h.load
  have u := t.2.ge.trans (h.gain_upper pa t.1)
  have z : 0 ≤ a * cap r e := by unfold cap; positivity
  by unfold point; nlinarith [Flag.norm_nonneg (average D w s (weighted κ m))]

end Balanced
end OrdinaryGeometry.Weighted
end
end

/- WeightedMove -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open GaussianFoundations.Integers (PrimePlace)
open GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Motives.Averages (gain)
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Weighted

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
   {w : Nat.Primes →₀ ℝ} {s : ℝ} {m : PrimePlace L → L.SubspaceFlag}
   {κ : PrimePlace L → ℝ} {r : ℕ} {a e : ℝ}

namespace Balanced

theorem gain_lower (h : Balanced D w s m κ r a e)
    (ok : ∀ᵐ ω ∂loads D w, 0 < markOrder D w s ω) (Y : L.SubspaceFlag) :
    (∫ ω, κ ω * response ω.2 (markOrder D w s ω) (m ω) Y ∂loads D w)
      ≤ gain D w s (weighted κ m) Y :=
  have b := h.loaded.marks.response (.const Y) measurable_snd
    (show Measurable (markOrder D w s) by fun_prop)
  integral_mono_ae (h.bound.mul b).integrable (integrable_gain D h.load Y)
    (ok.mono fun ω p => by
      dsimp only [weighted]
      rw [rampPairing_smul_left _ _ _ p (h.pos ω)]
      rcases (h.pos ω).eq_or_lt with t|t
      · simp [← t]
      · exact mul_le_mul_of_nonneg_left (rampPairing_anti _ _ _ (mul_pos t p)
          (mul_le_of_le_one_left p.le (h.le ω))) t.le)

theorem move_own (h : Balanced D w s m κ r a e)
    (τ : Aut L) {δ : ℝ} (small : ∀ᵐ ω ∂loads D w, κ ω ≠ 0 → d2 (τ • m ω) (m ω) ≤ δ) :
    d2 (τ • point D w s m κ) (point D w s m κ) ≤ r*a*δ :=
  let v := weighted κ m
  have t := h.load
  have eqWitness : average D w s (fun ω => τ • v ω) = τ • point D w s m κ :=
    map_eq D t (Aut.isEmb τ).toIsSpec (MulAction.surjective τ)
      (fun _ => Aut.bundle_smul_iff₂ τ) (fun _ => Aut.ht_smul τ) fun u p => rampPairing_aut u p τ
  by
    rw [← eqWitness, d2_comm, ← h.mass, ← integral_mul_const]
    refine (GaussianFoundations.SlidingFunctions.Averages.d2_le D t
      (t.marks.aut τ)).trans ?_
    exact integral_mono_ae (t.marks.d2 (t.marks.aut τ)).integrable
      (h.bound.integrable.mul_const _) (small.mono fun ω e => by
        dsimp only [v,weighted]
        rw [Flag.aut_smul,d2_smul _ _ (h.pos ω),d2_comm]
        by_cases nz : κ ω = 0
        · simp [nz]
        · exact mul_le_mul_of_nonneg_left (e nz) (h.pos ω))

end Balanced
end OrdinaryGeometry.Weighted
end
end

/- WeightedRigidity -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open GaussianFoundations.Integers (PrimePlace)
open GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Motives.Averages (gain)
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Weighted

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
   {w : Nat.Primes →₀ ℝ} {s : ℝ} {m : PrimePlace L → L.SubspaceFlag}
   {κ : PrimePlace L → ℝ} {r : ℕ} {a e : ℝ}

namespace Balanced
variable [Averaging L]

def excess (r : ℕ) (e a q b h : ℝ) :=
  cap r e ^ 2 + q - 2*r + 2*(b+h)/a

theorem close (h : Balanced D w s m κ r a e) (pa : 0 < a) (pe : 0 ≤ e)
    {Y : L.SubspaceFlag} (ht : Y.height ≠ ∞) {b : ℝ}
    (lt : r*a - b ≤ gain D w s (weighted κ m) Y) :
    d2 (a⁻¹ • point D w s m κ) Y ≤
      √(excess r e a (‖Y‖^2) b (Y.height.toReal / s)) :=
  have cmp : (r : ℝ) - (b + Y.height.toReal / s)/a ≤ a⁻¹ * pair (point D w s m κ) Y :=
    have hh : r*a - b ≤ pair (point D w s m κ) Y + Y.height.toReal / s :=
      lt.trans (gain_le D h.load ht)
    by rw [inv_mul_eq_div,sub_le_iff_le_add, ← add_div, le_div_iff₀ pa]; linarith
  have bnd : a⁻¹ * ‖point D w s m κ‖ ≤ cap r e :=
    by rw [inv_mul_eq_div,div_le_iff₀ pa,mul_comm (cap r e)]; exact h.norm_upper pa pe
  have nrm := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr pa.le)
    (Flag.norm_nonneg _)) bnd 2
  by
    refine Real.le_sqrt_of_sq_le ?_
    rw [d2_sq,Flag.norm_smul _ (inv_nonneg.mpr pa.le),
      pair_smul_left _ _ (inv_nonneg.mpr pa.le)]
    unfold excess
    rw [mul_div_assoc]
    linarith

theorem move (h : Balanced D w s m κ r a e) (pa : 0 < a) (pe : 0 ≤ e)
    {Y : L.SubspaceFlag} (ht : Y.height ≠ ∞) {b : ℝ}
    (lt : r*a - b ≤ gain D w s (weighted κ m) Y)
    (τ : Aut L) {δ : ℝ} (small : ∀ᵐ ω ∂loads D w, κ ω ≠ 0 → d2 (τ • m ω) (m ω) ≤ δ) :
    d2 (τ • Y) Y ≤
      2 * √(excess r e a (‖Y‖^2) b (Y.height.toReal / s)) + r*δ :=
  let Q := a⁻¹ • point D w s m κ
  have c := h.close pa pe ht lt
  have t : d2 (τ • Q) Q ≤ r*δ := by
    unfold Q
    rw [Flag.aut_smul,d2_smul _ _ (inv_nonneg.mpr pa.le),inv_mul_eq_div,div_le_iff₀ pa]
    exact (h.move_own τ small).trans_eq (by ring)
  have f : d2 (τ • Y) (τ • Q) = d2 Q Y := (d2_aut ..).trans (d2_comm _ _)
  have v := (d2_triangle (τ • Y) (τ • Q) Y).trans
    (add_le_add f.le (d2_triangle _ Q _))
  by
    change d2 Q Y ≤ _ at c
    linarith

end Balanced
end OrdinaryGeometry.Weighted
end
end

/- Batch -/
section
open GaussianFoundations.SlidingFunctions Filter Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace OrdinaryGeometry.Weighted

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    {r : ℕ} {a : ℝ} {U : Fin r → Set X}

structure Batch (ν : Measure X) (U : Fin r → Set X) (a : ℝ) : Prop where
  pos : 0 < a
  meas : ∀ i, MeasurableSet (U i)
  heavy : ∀ i, a ≤ ν.real (U i)
  disjoint : ∀ i j x, x ∈ U i → x ∈ U j → i = j

def factor (ν : Measure X) (U : Fin r → Set X) (a : ℝ) (i : Fin r) :=
  a / ν.real (U i)

def balance (ν : Measure X) (U : Fin r → Set X) (a : ℝ) (x : X) :=
  ∑ i, (U i).indicator (fun _ => factor ν U a i) x

namespace Batch

theorem factor_mem (h : Batch ν U a) (i) : factor ν U a i ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg h.pos.le measureReal_nonneg,div_le_one_of_le₀ (h.heavy i) measureReal_nonneg⟩

theorem at_cell (h : Batch ν U a) {x : X} {i} (m : x ∈ U i) :
    balance ν U a x = factor ν U a i :=
  by
    rw [balance,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact indicator_of_mem m _
    · exact fun j _ ne => indicator_of_notMem
        (show x ∉ U j from fun u => ne (h.disjoint j i x u m)) _

theorem cover {x : X} (nz : balance ν U a x ≠ 0) : ∃ i, x ∈ U i :=
  Classical.byContradiction fun no =>
    nz (Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (show x ∉ U i from fun m => no ⟨i,m⟩) _)

theorem mem (h : Batch ν U a) (x : X) : balance ν U a x ∈ Icc (0 : ℝ) 1 :=
  if e : balance ν U a x = 0 then by rw [e]; exact ⟨le_rfl,zero_le_one⟩
  else
    let ⟨i,m⟩ := cover e
    by rw [h.at_cell m]; exact h.factor_mem i

theorem bounded (h : Batch ν U a) : BddReal (balance ν U a) :=
  ⟨by
    unfold balance
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (h.meas i),
    1, fun x => (abs_of_nonneg (h.mem x).1).trans_le (h.mem x).2⟩

theorem mass (h : Batch ν U a) (i) :
    ∫ x in U i, balance ν U a x ∂ν = a :=
  calc
    _ = ∫ _ in U i, factor ν U a i ∂ν :=
      setIntegral_congr_fun (h.meas i) fun _ hx => h.at_cell hx
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,factor,mul_div_cancel₀ _ (h.pos.trans_le (h.heavy i)).ne']

variable [IsFiniteMeasure ν]

theorem total (h : Batch ν U a) : ∫ x, balance ν U a x ∂ν = r*a :=
  let v (i) : X → ℝ := (U i).indicator (fun _ => factor ν U a i)
  have he (i) : ∫ x, v i x ∂ν = a :=
    by
      unfold v
      rw [integral_indicator_const _ (h.meas i),smul_eq_mul,factor,
        mul_div_cancel₀ _ (h.pos.trans_le (h.heavy i)).ne']
  have m (i) (_ : i ∈ Finset.univ) : Integrable (v i) ν :=
    (integrable_const _).indicator (h.meas i)
  by
    change (∫ x, ∑ i, v i x ∂ν) = _
    rw [integral_finsetSum _ m]
    simp [he]

end Batch
end OrdinaryGeometry.Weighted
end
end

/- BatchLower -/
section
open GaussianFoundations.SlidingFunctions Filter Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace OrdinaryGeometry.Weighted

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    {r : ℕ} {a : ℝ} {U : Fin r → Set X}

namespace Batch

theorem integral_eq (h : Batch ν U a) {R : X → ℝ} (int : Integrable R ν) :
    ∫ x, balance ν U a x * R x ∂ν =
      ∑ i, factor ν U a i * ∫ x in U i, R x ∂ν :=
  let v (i) := (U i).indicator (fun x => factor ν U a i * R x)
  have he (i) : ∫ x, v i x ∂ν = factor ν U a i * ∫ x in U i, R x ∂ν :=
    by unfold v; rw [integral_indicator (h.meas i),integral_const_mul]
  have m (i) (_ : i ∈ Finset.univ) : Integrable (v i) ν :=
    (int.const_mul _).indicator (h.meas i)
  have eqWitness (x) : balance ν U a x * R x = ∑ i, v i x := by
    rw [balance,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by by_cases t : x ∈ U i <;> simp [v,t]
  by
    simp only [eqWitness]
    rw [integral_finsetSum _ m]
    exact Finset.sum_congr rfl fun i _ => he i

theorem lower (h : Batch ν U a) {R : X → ℝ} (int : Integrable R ν)
    (b : Fin r → ℝ) {δ : ℝ} (p : 0 ≤ δ)
    (low : ∀ i, ν.real (U i) * b i - δ ≤ ∫ x in U i, R x ∂ν) :
    a * (∑ i, b i) - r * δ ≤ ∫ x, balance ν U a x * R x ∂ν :=
  have cmp (i) (_ : i ∈ Finset.univ) : a * b i - δ ≤
      factor ν U a i * (∫ x in U i, R x ∂ν) :=
    have v := h.factor_mem i
    have le := mul_le_mul_of_nonneg_left (low i) v.1
    have e : factor ν U a i * ν.real (U i) = a :=
      div_mul_cancel₀ _ (h.pos.trans_le (h.heavy i)).ne'
    by
      rw [mul_sub, ← mul_assoc, e] at le
      exact (sub_le_sub_left (mul_le_of_le_one_left p v.2) _).trans le
  by
    rw [h.integral_eq int]
    simpa only [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum cmp

end Batch
end OrdinaryGeometry.Weighted
end
end

/- TestRegion -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)


open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ} {S : Set GalQ}

def central (γ : Z →ₜ* GalQ) (S : Set GalQ) : Set Z := box γ S (-1/4) (1/4)
def lamp (γ : Z →ₜ* GalQ) (S : Set GalQ) := (central γ S).indicator (fun _ => (1:ℝ))
def test (z : Z) (S : Set GalQ) := relative T z ⁻¹' central T.galois S

theorem central_support : ∀ z ∈ central γ S, |Z.pos z| ≤ 1 :=
  box_support (by norm_num) (by norm_num)

theorem lamp_step (k : StableSet γ M (γ ⁻¹' S)) : Step γ M (lamp γ S) :=
  (k.inter (StableSet.segment _ _)).constant zero_le_one central_support

theorem lamp_mass (m : MeasurableSet S) :
    (∫ z, lamp γ S z) = (angular γ (1/4)).real S := by
  rw [lamp,central,integral_indicator_const _ (box_meas m _ _),smul_eq_mul,mul_one,
    measureReal_def,box_mass m,show ((1:ℝ)/4 - -1/4)/2 = 1/4 by norm_num]
  rfl

theorem test_meas (z : Z) (m : MeasurableSet S) : MeasurableSet (test T z S) :=
  (box_meas m _ _).preimage (relative_meas T z)

theorem test_mass (z : Z) (m : MeasurableSet S) :
    T.total (lamp T.galois S) z = (channel D z).real (test T z S) :=
  have eqWitness (ω) : lamp T.galois S (relative T z ω) =
      (test T z S).indicator (fun _ => (1:ℝ)) ω := by
        by_cases e : relative T z ω ∈ central T.galois S <;> simp [lamp,test,e]
  have supp (ω) (nz : lamp T.galois S (relative T z ω) ≠ 0) :
      |Z.pos (relative T z ω)| ≤ 1 :=
    central_support _ (show relative T z ω ∈ central T.galois S from
      Classical.byContradiction fun no => nz (indicator_of_notMem no _))
  by
    change (∫ ω, lamp T.galois S (relative T z ω) ∂weights D) = _
    rw [to_channel T z supp]
    simp only [eqWitness]
    rw [integral_indicator_const _ (test_meas T z m),smul_eq_mul,mul_one]

theorem test_disjoint (k : ∀ z, Z.pos z < 1/2 → f z = 0) (z : Z) :
    f z = 0 ∨ lamp γ S z = 0 :=
  or_iff_not_imp_left.mpr fun h => indicator_of_notMem
    (show z ∉ central γ S from fun e => h (k _ (lt_trans e.2.2 (by norm_num)))) _

def sample (M : Coefs 101) (N n : ℕ) (z : Z) :=
  raw c (adjusted M) T.galois N n ∘ relative T z

def signal (M : Coefs 101) (N n : ℕ) (z : Z) (Y : L.SubspaceFlag) (ω : PrimePlace L) :=
  response ω.2 (markOrder D (charges z) (exp (Z.pos z - 0)) ω) (sample T c M N n z ω) Y

theorem sample_loaded (p : 0 < N) (hs : N + (adjusted M).slack ≤ n) (z : Z) :
    Loaded (charges z) (exp (Z.pos z - 0)) (sample T c M N n z) :=
  ⟨Marks.weights_nonneg _ _,exp_pos _,
    (raw_bound c (adjusted M) T.galois p hs).comp (relative_meas T z)⟩

theorem signal_bound (p : 0 < N) (hs : N + (adjusted M).slack ≤ n) (z : Z) (Y : L.SubspaceFlag) :
    BddReal (signal T c M N n z Y) :=
  (sample_loaded T c p hs z).marks.response (.const Y) measurable_snd
    (show Measurable (markOrder D (charges z) (exp (Z.pos z - 0))) by fun_prop)

theorem order_ae (D : PrimeDivisors L Nat.Primes) (z : Z) :
    ∀ᵐ ω ∂channel D z, 0 < markOrder D (charges z) (exp (Z.pos z-0)) ω := by
  rw [channel_eq]
  exact ((ae_restrict_of_ae (order_pos D z)).and (ae_restrict_mem (wide_meas z))).mono
    fun _ e => by rw [order_eq e.2]; exact e.1

theorem signal_eq (z : Z) (Y : L.SubspaceFlag) (m : MeasurableSet S) :
    gainAt T c (adjusted M) N n (lamp T.galois S) z Y =
      ∫ ω in test T z S, signal T c M N n z Y ω ∂channel D z :=
  have supp (ω : PrimePlace L) (e : ω ∈ test T z S) :=
    central_support _ (show relative T z ω ∈ central T.galois S from e)
  by
    rw [lamp,gain_cut T c _ _ _ (show MeasurableSet (central T.galois S) from box_meas m _ _),channel_eq,Measure.restrict_restrict
      (test_meas T z m),inter_eq_left.mpr (show test T z S ⊆ wide z from
        fun ω h => mem_wide T (supp ω h))]
    apply setIntegral_congr_fun (test_meas T z m)
    intro ω e
    rw [signal,order_eq (mem_wide T (supp ω e))]
    simp [reply,weighed,sample]

end OrdinaryGeometry.Cosets
end
end

/- FixedTests -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

def readout (T : Tower D Z) (c : Lead R) (M : Coefs 101)
    (N n : ℕ → ℕ) (f : Z → ℝ) (u : ℕ × Z) :=
  signal T c M (N u.1) (n u.1) u.2 (aggregate T c M (N u.1) (n u.1) f u.2)

namespace Optimal

variable [Averaging L]

theorem test_limit (o : Optimal T c M N n ξ f)
    (k : StableSet T.galois M (T.galois ⁻¹' S)) (m : MeasurableSet S) :
    Tendsto (fun u => (channel D u.2).real (test T u.2 S)) (onBands Z ξ)
      (𝓝 ((angular T.galois (1/4)).real S)) :=
  by simpa only [test_mass T _ m,lamp_mass m] using o.total (lamp_step k)

theorem readout_low (o : Optimal T c M N n ξ f)
    (zero : ∀ z, Z.pos z < 1/2 → f z = 0)
    (k : StableSet T.galois M (T.galois ⁻¹' S)) (m : MeasurableSet S)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ u in onBands Z ξ, (channel D u.2).real (test T u.2 S) - ε ≤
      ∫ ω in test T u.2 S, readout T c M N n f u ω ∂channel D u.2 :=
  have t := (o.test_limit k m).eventually_lt_const (lt_add_of_pos_right _ (half_pos p))
  have b := o.signed (lamp_step k) (test_disjoint zero) _ (half_pos p)
  (t.and b).mono fun u e => by
    have q := e.2
    dsimp only at q
    rw [lamp_mass m,payoff,signal_eq T c _ _ m] at q
    unfold readout
    exact (sub_le_iff_le_add.mpr (by linarith [e.1]))

theorem fixed_cells (o : Optimal T c M N n ξ f) (h : RegularSystem H M)
    (zero : ∀ z, Z.pos z < 1/2 → f z = 0)
    (A : Partition (H : Set GalQ) (rowMap M) d) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ u in onBands Z ξ, ∀ j : Fin A.size,
      (channel D u.2).real (test T u.2 {x | A.cell x = j}) - ε ≤
      ∫ ω in test T u.2 {x | A.cell x = j}, readout T c M N n f u ω ∂channel D u.2 :=
  Filter.eventually_all.mpr fun j =>
    o.readout_low zero (h.stable_cell A j) (A.clopen j).2.measurableSet p

theorem finite_height (o : Optimal T c M N n ξ f) :
    ∀ᶠ u in onBands Z ξ, (aggregate T c M (N u.1) (n u.1) f u.2).height ≠ ∞ :=
  o.slack.mono fun _ e =>
    ne_top_of_le_ne_top (by simp) (T.height_avg_le (weighed_marked c _ _ o.step e.1 e.2) _ _)

end Optimal
end OrdinaryGeometry.Cosets
end
end

/- MovingCells -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

open OrdinaryGeometry.Weighted

variable (T) (A : Partition (H : Set GalQ) (rowMap M) d)
    (z : Z) (V : Set (PrimePlace L))

def pool (H : Subgroup GalQ) := V ∪ test T z (H : Set GalQ)ᶜ
def sector (j : Fin A.size) := test T z {x | A.cell x = j}
def portion (j : Fin A.size) := sector T A z j ∩ pool (H := H) T z V

theorem sector_meas (j : Fin A.size) : MeasurableSet (sector T A z j) :=
  test_meas T z (A.clopen j).2.measurableSet

theorem sector_side (j : Fin A.size) {ω} (m : ω ∈ sector T A z j) :
    T.galois (relative T z ω) ∈ H ↔ A.center j ∈ H :=
  have t := A.side (T.galois (relative T z ω))
  by rw [show A.cell (T.galois (relative T z ω)) = j from m.1] at t; exact t

theorem portion_out {j} (e : A.center j ∉ H) : portion T A z V j = sector T A z j :=
  inter_eq_left.mpr fun _ m => Or.inr ⟨mt (sector_side T A z j m).mp e,m.2⟩

theorem portion_in {j} (e : A.center j ∈ H) : portion T A z V j ⊆ V :=
  fun _ m => m.2.resolve_right fun k => k.1 ((sector_side T A z j m.1).mpr e)

theorem pool_mass (h : RegularSystem H M) (sub : V ⊆ test T z (H : Set GalQ)) :
    (channel D z).real (pool (H := H) T z V) =
      (channel D z).real V + (channel D z).real (test T z (H : Set GalQ)ᶜ) :=
  measureReal_union (Set.disjoint_left.mpr fun _ m e => e.1 (sub m).1)
    (test_meas T z h.cl.2.measurableSet.compl)

theorem portion_sum (sub : V ⊆ test T z (H : Set GalQ)) :
    ∑ i, (channel D z).real (portion T A z V i) =
      (channel D z).real (pool (H := H) T z V) :=
  let U := pool (H := H) T z V
  let P (ω) := A.cell (T.galois (relative T z ω))
  have steady (i) : MeasurableSet (P ⁻¹' {i}) :=
    ((A.clopen i).2.measurableSet.preimage
      (show Measurable T.galois from T.galois.continuous.measurable)).preimage (relative_meas T z)
  have cut (i) : portion T A z V i = (P ⁻¹' {i}) ∩ U :=
    Set.Subset.antisymm (fun _ m => ⟨m.1.1,m.2⟩)
      fun _ m => ⟨⟨m.1,m.2.elim (fun v => (sub v).2) (fun v => v.2)⟩,m.2⟩
  have t := sum_measureReal_preimage_singleton (μ := (channel D z).restrict U)
    Finset.univ (f := P) (fun i _ => steady i)
  by
    simp only [Finset.coe_univ,preimage_univ,measureReal_restrict_apply_univ] at t
    rw [← show ∑ i, ((channel D z).restrict U).real (P ⁻¹' {i}) =
      (channel D z).real (pool (H := H) T z V) from t]
    exact Finset.sum_congr rfl fun i _ => by rw [cut,measureReal_restrict_apply (steady i)]

end OrdinaryGeometry.Cosets
end
end

/- SelectMask -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

open OrdinaryGeometry.Weighted

variable {A : Partition (H : Set GalQ) (rowMap M) d}
    {z : Z} {V : Set (PrimePlace L)} {δ b : ℝ}

def pack (T : Tower D Z) (A : Partition (H : Set GalQ) (rowMap M) d)
    (z : Z) (V : Set (PrimePlace L)) (a : A.choices) (i : Fin M.s) :=
  portion T A z V (a.val i)

theorem make_batch (h : RegularSystem H M) (m : MeasurableSet V) (a : A.choices)
    (p : 0 < b) (heavy : ∀ i, b ≤ (channel D z).real (portion T A z V (a.val i))) :
    Batch (channel D z) (pack T A z V a) b :=
  ⟨p, fun i => (sector_meas T A z (a.val i)).inter
    (m.union (test_meas T z h.cl.2.measurableSet.compl)),heavy,
    fun i _ ω hi hj => a.property.inj
      ((show A.cell (T.galois (relative T z ω)) = a.val i from hi.1.1).symm.trans hj.1.1)⟩

namespace Optimal
variable [Averaging L]

theorem select (o : Optimal T c M N n ξ f) (h : RegularSystem H M)
    (p : 0 < δ) (qa : A.Adequate (angular T.galois (1/4)) (δ/2)) :
    ∀ᶠ u in onBands Z ξ, ∀ V, MeasurableSet V → V ⊆ test T u.2 (H : Set GalQ) →
      δ ≤ (channel D u.2).real V →
      ∃ a : A.choices, Batch (channel D u.2) (pack T A u.2 V a)
        (tolerance (Fin A.size) (δ/2)) :=
  let μ := angular T.galois (1/4)
  have qc := qa.eventual (l := onBands Z ξ)
    (w := fun u i => (channel D u.2).real (sector T A u.2 i)) (half_pos p)
    (fun i => o.test_limit (h.stable_cell A i) (A.clopen i).2.measurableSet)
  have ti := o.test_limit (S := (H : Set GalQ)ᶜ) h.stable_H.compl h.cl.2.measurableSet.compl
  have large := ti.eventually_const_lt (sub_lt_self _ (half_pos p))
  (qc.and large).mono fun u e V m s v =>
    let w (i) := (channel D u.2).real (portion T A u.2 V i)
    have mass : μ.real (H : Set GalQ)ᶜ + δ/2 ≤ ∑ i, w i := by
      unfold w
      rw [portion_sum T A _ _ s,pool_mass T _ _ h s]
      unfold μ
      linarith [e.2]
    let ⟨a,pick,hv⟩ := e.1 w (fun _ => measureReal_nonneg)
      (fun _ => measureReal_mono inter_subset_left) mass
    ⟨⟨a,pick⟩,make_batch h m ⟨a,pick⟩ (tolerance_pos (half_pos p)) hv⟩

end Optimal
end OrdinaryGeometry.Cosets
end
end

/- PackWeights -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

open OrdinaryGeometry.Weighted

variable {A : Partition (H : Set GalQ) (rowMap M) d}
    {z : Z} {V : Set (PrimePlace L)} {δ b : ℝ}

variable {a : A.choices}

theorem weighing {i j : ℕ} (p : 0 < i) (hs : i + (adjusted M).slack ≤ j)
    (fit : A.fits c a i j) (batch : Batch (channel D z) (pack T A z V a) b) :
    Balanced D (charges z) (exp (Z.pos z - 0)) (sample T c M i j z)
      (balance (channel D z) (pack T A z V a) b) M.s b (c.C / √i) :=
  let ⟨ρ,y,orth,close⟩ := fit
  ⟨sample_loaded T c p hs z,fun ω => raw_neutral c (adjusted M) T.galois i j (relative T z ω),batch.bounded,
    fun _ => (batch.mem _).1,fun _ => (batch.mem _).2,batch.total,
    ρ,y,pack T A z V a,orth,batch.meas,batch.mass,fun _ e => Batch.cover e,
    fun k ω e => close k (T.galois (relative T z ω)) e.1.1⟩

open GaussianFoundations.Motives.Averages (gain)

theorem weighted_low {i j : ℕ} (p : 0 < i) (hs : i + (adjusted M).slack ≤ j)
    (fit : A.fits c a i j) (batch : Batch (channel D z) (pack T A z V a) b)
    {Y : L.SubspaceFlag} (v : Fin M.s → ℝ) (nn : 0 ≤ δ)
    (low : ∀ l, (channel D z).real (pack T A z V a l) * v l - δ ≤
      ∫ ω in pack T A z V a l, signal T c M i j z Y ω ∂channel D z) :
    b * (∑ l, v l) - M.s * δ ≤
      gain D (charges z) (exp (Z.pos z - 0))
        (weighted (balance (channel D z) (pack T A z V a) b) (sample T c M i j z)) Y :=
  (batch.lower (signal_bound T c p hs z Y).integrable v nn low).trans
    ((weighing p hs fit batch).gain_lower (order_ae D z) Y)

namespace Optimal

theorem all_fit (o : Optimal T c M N n ξ f) (A : Partition (H : Set GalQ) (rowMap M) d) :
    ∀ᶠ u in onBands Z ξ, ∀ a : A.choices, A.fits c a (N u.1) (n u.1) :=
  ((o.grow.comp (typical_fst _)).eventually (A.fits_all c)).mono fun u e a =>
    e a _ (o.le u.1)

theorem stair_cost (o : Optimal T c M N n ξ f) :
    Tendsto (fun u => c.C / √(N u.1)) (onBands Z ξ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (o.grow.comp (typical_fst _))))

theorem amplitude (o : Optimal T c M N n ξ f) :
    Tendsto (fun u => ‖aggregate T c M (N u.1) (n u.1) f u.2‖)
      (onBands Z ξ) (𝓝 (√(M.s : ℝ))) :=
  o.optimal.sqrt.congr' (.of_forall fun _ => Real.sqrt_sq (Flag.norm_nonneg _))

end Optimal
end OrdinaryGeometry.Cosets
end
end

/- Boost -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

open OrdinaryGeometry.Weighted

variable {A : Partition (H : Set GalQ) (rowMap M) d}
    {z : Z} {V : Set (PrimePlace L)} {δ b : ℝ}

variable {a : A.choices} {ε η : ℝ} {Y : L.SubspaceFlag}

def bonus {s : ℕ} (j : Fin s) (η : ℝ) (i : Fin s) : ℝ :=
  1 + if i = j then η else 0

theorem sum_bonus {s : ℕ} (j : Fin s) (η : ℝ) :
    ∑ i, bonus j η i = s + η :=
  by simp [bonus, Finset.sum_add_distrib]

def FloorAt (T : Tower D Z) (A : Partition (H : Set GalQ) (rowMap M) d)
    (z : Z) (w : PrimePlace L → ℝ) (ε : ℝ) : Prop :=
  ∀ j, (channel D z).real (sector T A z j) - ε ≤
    ∫ ω in sector T A z j, w ω ∂channel D z

theorem boost {w : PrimePlace L → ℝ} (int : Integrable w (channel D z))
    (p : 0 ≤ ε) (q : 0 ≤ η) (large : ∀ ω ∈ V, 1 + η ≤ w ω)
    (base : FloorAt T A z w ε)
    (batch : Batch (channel D z) (pack T A z V a) b)
    {j} (inside : A.center (a.val j) ∈ H) (i) :
    (channel D z).real (pack T A z V a i) * bonus j η i - ε ≤
      ∫ ω in pack T A z V a i, w ω ∂channel D z :=
  if e : A.center (a.val i) ∈ H then
    have le : bonus j η i ≤ 1 + η :=
      add_le_add le_rfl (by split <;> first | exact le_rfl | exact q)
    have lb : ∀ ω ∈ pack T A z V a i, bonus j η i ≤ w ω :=
      fun ω hw => le.trans (large ω (portion_in T A z V e hw))
    have t := setIntegral_mono_on (μ := channel D z) (f := fun _ => bonus j η i)
      (integrable_const _) int.integrableOn (batch.meas i) lb
    by rw [setIntegral_const,smul_eq_mul] at t; exact (sub_le_self _ p).trans t
  else
    have ne : i ≠ j := fun t => e (t.symm ▸ inside)
    by
      simp only [pack,portion_out T A z V e,bonus,ite_eq_right ne,add_zero,mul_one]
      exact base _

variable [Averaging L]

theorem boost_upper {i j : ℕ} (p : 0 < i) (hs : i + (adjusted M).slack ≤ j)
    (fit : A.fits c a i j) (batch : Batch (channel D z) (pack T A z V a) b)
    (h : RegularSystem H M) (ht : Y.height ≠ ∞)
    (pe : 0 ≤ ε) (q : 0 ≤ η)
    (large : ∀ ω ∈ V, 1 + η ≤ signal T c M i j z Y ω)
    (base : FloorAt T A z (signal T c M i j z Y) ε) :
    b * (M.s + η) - M.s * ε ≤
      b * cap M.s (c.C / √i) * ‖Y‖ + Y.height.toReal / exp (Z.pos z - 0) :=
  let ⟨l,inside⟩ := h.hit A a.val a.property
  have t := weighted_low p hs fit batch (bonus l η) pe
    (boost (signal_bound T c p hs z Y).integrable pe q large base batch inside)
  by
    rw [sum_bonus] at t
    exact t.trans ((weighing p hs fit batch).gain_upper batch.pos ht)

end OrdinaryGeometry.Cosets
end
end

/- Tail -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

open OrdinaryGeometry.Weighted

variable {A : Partition (H : Set GalQ) (rowMap M) d}
    {z : Z} {V : Set (PrimePlace L)} {δ b : ℝ}

variable {a : A.choices} {ε η : ℝ} {Y : L.SubspaceFlag}

variable [Averaging L]

namespace Optimal

theorem ceiling_limit (o : Optimal T c M N n ξ f) (b : ℝ) :
    Tendsto (fun u => b * cap M.s (c.C / √(N u.1)) * ‖aggregate T c M (N u.1) (n u.1) f u.2‖ +
      costHeight T c M (N u.1) (n u.1) f u.2) (onBands Z ξ) (𝓝 (b * M.s)) :=
  have t : Tendsto (fun u => cap M.s (c.C / √(N u.1))) (onBands Z ξ)
      (𝓝 (√(M.s : ℝ))) := by
    simpa [cap] using (o.stair_cost.mul_const (M.s : ℝ)).const_add (√(M.s : ℝ))
  by
    simpa only [add_zero,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg M.s)] using
      (((t.const_mul b).mul o.amplitude).add o.height)

theorem tail (o : Optimal T c M N n ξ f) (h : RegularSystem H M)
    (zero : ∀ z, Z.pos z < 1/2 → f z = 0)
    (q : 0 < η) (p : 0 < δ) :
    ∀ᶠ u in onBands Z ξ, ∀ V, MeasurableSet V → V ⊆ test T u.2 (H : Set GalQ) →
      (∀ ω ∈ V, 1 + η ≤ readout T c M N n f u ω) → (channel D u.2).real V < δ :=
  let ⟨d,A,qa⟩ := h.catalog T.surjective (1/4) (half_pos p)
  let b := tolerance (Fin A.size) (δ/2)
  have pb : 0 < b := tolerance_pos (half_pos p)
  let ε := b * η / (2*M.s)
  have s := o.dim
  have ep : 0 < ε := by unfold ε; positivity
  have gap : b * M.s < b * (M.s + η) - M.s*ε := by
    have e : ε * (2*M.s) = b * η := div_mul_cancel₀ _ (by positivity)
    linarith [mul_pos pb q]
  have lt := (o.ceiling_limit b).eventually_lt_const gap
  have fix := o.fixed_cells h zero A ep
  have fit := o.all_fit A
  have sel := o.select h p qa
  ((sel.and (fit.and fix)).and (o.slack.and (o.finite_height.and lt))).mono fun u e V m sub high =>
    lt_of_not_ge fun big =>
      let ⟨a,batch⟩ := e.1.1 V m sub big
      e.2.2.2.not_ge (boost_upper e.2.1.1 e.2.1.2 (e.1.2.1 a) batch h e.2.2.1 ep.le q.le
        high e.1.2.2)

end Optimal
end OrdinaryGeometry.Cosets
end
end

/- AbsError -/
section
open GaussianFoundations.SlidingFunctions Filter Set MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace OrdinaryGeometry.Weighted

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {w : X → ℝ} {S V : Set X} {η C : ℝ}

def hot (S : Set X) (w : X → ℝ) (η : ℝ) := S ∩ {x | 1 + η ≤ w x}

theorem hot_meas (hs : MeasurableSet S) (m : Measurable w) :
    MeasurableSet (hot S w η) :=
  hs.inter (measurableSet_le measurable_const m)

theorem l1_upper (hs : MeasurableSet S) (h : BddReal w)
    (b : ∀ x, w x ≤ C) (p : 0 ≤ η) :
    (∫ x in S, |w x - 1| ∂ν) ≤
      ν.real S * (1 + 2*η) - (∫ x in S, w x ∂ν) + ν.real (hot S w η)*(2*C) :=
  let v := (hot S w η).indicator (fun _ => 2*C)
  have bound (x) (hx : x ∈ S) : |w x - 1| ≤ (1 + 2*η - w x) + v x := by
    unfold v
    by_cases e : x ∈ hot S w η
    · rw [indicator_of_mem e,abs_le]
      have u : 1 + η ≤ w x := e.2
      constructor <;> linarith [b x]
    · have l : w x < 1 + η := lt_of_not_ge fun t => e ⟨hx,t⟩
      rw [indicator_of_notMem e,abs_le]
      constructor <;> linarith
  have int : IntegrableOn v S ν := (integrable_const _).indicator (hot_meas hs h.1)
  have w' : IntegrableOn w S ν := h.integrable
  have a : IntegrableOn (fun x => |w x - 1|) S ν := (w'.sub (integrable_const _)).abs
  have d : IntegrableOn (fun x => 1 + 2*η - w x) S ν := (integrable_const _).sub w'
  have t := setIntegral_mono_on a (show IntegrableOn (fun x => (1 + 2*η - w x) + v x) S ν
    from d.add int) hs bound
  by
    rw [integral_add d int,integral_sub (integrable_const _) w',setIntegral_const,
      smul_eq_mul] at t
    unfold v at t
    rw [setIntegral_indicator (hot_meas hs h.1),inter_eq_right.mpr
      (show hot S w η ⊆ S from inter_subset_left),setIntegral_const,smul_eq_mul] at t
    exact t

theorem l1_lower (h : Integrable w ν) (sub : V ⊆ S) :
    ν.real V - (∫ x in S, |w x - 1| ∂ν) ≤ ∫ x in V, w x ∂ν :=
  have m : Integrable (fun x => |w x - 1|) ν :=
    (h.sub (integrable_const _)).abs
  have le : (∫ x in V, 1 - w x ∂ν) ≤ ∫ x in V, |w x - 1| ∂ν :=
    integral_mono ((integrable_const _).sub h.integrableOn) m.integrableOn
      fun x => by simpa only [neg_sub] using neg_le_abs (w x - 1)
  have t := le.trans (setIntegral_mono_set m.integrableOn
    (.of_forall fun _ => abs_nonneg _) (.of_forall sub))
  by
    rw [integral_sub (integrable_const _) h.integrableOn,setIntegral_const,smul_eq_mul,mul_one] at t
    exact sub_le_comm.mp t

end OrdinaryGeometry.Weighted
end
end

/- Concentration -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

open OrdinaryGeometry.Weighted

variable {A : Partition (H : Set GalQ) (rowMap M) d}
    {z : Z} {V : Set (PrimePlace L)} {δ b : ℝ}

variable {a : A.choices} {ε η : ℝ} {Y : L.SubspaceFlag}

def deviation (T : Tower D Z) (c : Lead R) (M : Coefs 101)
    (N n : ℕ → ℕ) (f : Z → ℝ) (H : Subgroup GalQ) (u : ℕ × Z) :=
  ∫ ω in test T u.2 (H : Set GalQ), |readout T c M N n f u ω - 1| ∂channel D u.2

theorem signal_le (i j : ℕ) (ω : PrimePlace L) :
    signal T c M i j z Y ω ≤ ‖Y‖ :=
  le_of_abs_le ((abs_rampPairing_le ..).trans
    (mul_le_of_le_one_left (Flag.norm_nonneg _) (raw_norm c (adjusted M) T.galois i j _)))

namespace Optimal

variable [Averaging L]

theorem concentrate (o : Optimal T c M N n ξ f) (h : RegularSystem H M)
    (zero : ∀ z, Z.pos z < 1/2 → f z = 0) :
    Tendsto (deviation T c M N n f H) (onBands Z ξ) (𝓝 0) :=
  let B := (angular T.galois (1/4)).real (H : Set GalQ) + 1
  let C := √(M.s : ℝ) + 1
  have pb : 0 < B := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have pc : 0 < C := add_pos_of_nonneg_of_pos (sqrt_nonneg _) one_pos
  have m := h.cl.2.measurableSet
  have amount := (o.test_limit h.stable_H m).eventually_lt_const
    (lt_add_one ((angular T.galois (1/4)).real (H : Set GalQ)))
  have norm := o.amplitude.eventually_lt_const (lt_add_one (√(M.s : ℝ)))
  Metric.tendsto_nhds.mpr fun ε q =>
    let η := ε / (8*B)
    let δ := ε / (8*C)
    have p : 0 < η := by unfold η; positivity
    have r : 0 < δ := by unfold δ; positivity
    have a1 : η * (8*B) = ε := div_mul_cancel₀ _ (by positivity)
    have a2 : δ * (8*C) = ε := div_mul_cancel₀ _ (by positivity)
    have lo := o.readout_low zero h.stable_H m (half_pos q)
    have hi := o.tail h zero p r
    ((o.slack.and (amount.and norm)).and (lo.and hi)).mono fun u e =>
      let S := test T u.2 (H : Set GalQ)
      let w := readout T c M N n f u
      let ν := channel D u.2
      have hw : BddReal w := signal_bound T c e.1.1.1 e.1.1.2 _ _
      have bound (ω) : w ω ≤ C := (signal_le _ _ ω).trans e.1.2.2.le
      have x := l1_upper (ν := ν) (test_meas T u.2 m) hw bound p.le
      have v : ν.real (hot S w η) < δ :=
        e.2.2 _ (hot_meas (test_meas T u.2 m) hw.1) inter_subset_left fun _ t => t.2
      have y := mul_lt_mul_of_pos_right v (show 0 < 2*C by positivity)
      have t := mul_lt_mul_of_pos_right (show ν.real S < B from e.1.2.1)
        (show 0 < 2*η by positivity)
      have l : ν.real S - ε/2 ≤ ∫ ω in S, w ω ∂ν := e.2.1
      have n0 : 0 ≤ deviation T c M N n f H u := integral_nonneg fun _ => abs_nonneg _
      by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg n0]
        change (∫ ω in S, |w ω - 1| ∂ν) < ε
        change (∫ ω in S, |w ω - 1| ∂ν) ≤ ν.real S * (1 + 2*η) -
          (∫ ω in S, w ω ∂ν) + ν.real (hot S w η)*(2*C) at x
        linarith only [x,y,t,l,a1,a2]

end Optimal
end OrdinaryGeometry.Cosets
end
end

/- PackMove -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

open OrdinaryGeometry.Weighted

variable {A : Partition (H : Set GalQ) (rowMap M) d}
    {z : Z} {V : Set (PrimePlace L)} {δ b : ℝ}

variable {a : A.choices} {ε η : ℝ} {Y : L.SubspaceFlag}

open OrdinaryGeometry.Weighted.Balanced

theorem pack_lower {w : PrimePlace L → ℝ} (int : Integrable w (channel D z))
    (sub : V ⊆ test T z (H : Set GalQ))
    (low : (∫ ω in test T z (H : Set GalQ), |w ω - 1| ∂channel D z) ≤ ε)
    (base : FloorAt T A z w ε) (j : Fin A.size) :
    (channel D z).real (portion T A z V j) - ε ≤
      ∫ ω in portion T A z V j, w ω ∂channel D z :=
  if e : A.center j ∈ H then
    (sub_le_sub_left low _).trans (l1_lower int ((portion_in T A z V e).trans sub))
  else
    by rw [portion_out T A z V e]; exact base _

variable [Averaging L]

theorem pack_move {i j : ℕ} (p : 0 < i) (hs : i + (adjusted M).slack ≤ j)
    (fit : A.fits c a i j) (batch : Batch (channel D z) (pack T A z V a) b)
    (ht : Y.height ≠ ∞) (pe : 0 ≤ ε)
    (sub : V ⊆ test T z (H : Set GalQ))
    (low : (∫ ω in test T z (H : Set GalQ), |signal T c M i j z Y ω - 1| ∂channel D z) ≤ ε)
    (base : FloorAt T A z (signal T c M i j z Y) ε)
    (τ : Aut L)
    (small : ∀ᵐ ω ∂channel D z, ω ∈ pool (H := H) T z V →
      d2 (τ • sample T c M i j z ω) (sample T c M i j z ω) ≤ sizeError c i) :
    d2 (τ • Y) Y ≤
      2 * √(excess M.s (c.C / √i) b (‖Y‖^2) (M.s * ε) (Y.height.toReal / exp (Z.pos z - 0))) +
        M.s * sizeError c i :=
  have t := weighted_low (Y := Y) p hs fit batch (fun _ => 1) pe (fun _ =>
    by rw [mul_one]; exact pack_lower (signal_bound T c p hs z Y).integrable sub low base _)
  have st : ∀ᵐ ω ∂channel D z, balance (channel D z) (pack T A z V a) b ω ≠ 0 →
      d2 (τ • sample T c M i j z ω) (sample T c M i j z ω) ≤ sizeError c i :=
    small.mono fun _ e nz =>
      let ⟨_,m⟩ := Batch.cover nz
      e m.2
  by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      mul_comm b (M.s : ℝ)] at t
    exact (weighing p hs fit batch).move batch.pos
      (div_nonneg c.C_pos.le (sqrt_nonneg _)) ht t τ st

end OrdinaryGeometry.Cosets
end
end

/- Movement -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal Classical
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    {T : Tower D Z} {R : Digits L 101} {c : Lead R}

open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {H : Subgroup GalQ} {d : ℕ}


variable {S : Set GalQ}

open OrdinaryGeometry.Weighted

variable {A : Partition (H : Set GalQ) (rowMap M) d}
    {z : Z} {V : Set (PrimePlace L)} {δ b : ℝ}

variable {a : A.choices} {ε η : ℝ} {Y : L.SubspaceFlag}

open OrdinaryGeometry.Weighted.Balanced

namespace Optimal

theorem error_limit (o : Optimal T c M N n ξ f) :
    Tendsto (fun u => sizeError c (N u.1)) (onBands Z ξ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (o.grow.comp (typical_fst _))))

variable [Averaging L]

theorem movement_gap (o : Optimal T c M N n ξ f) (pb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u in onBands Z ξ,
      2 * √(excess M.s (c.C / √(N u.1)) b
        (energy T c M (N u.1) (n u.1) f u.2) (M.s * ε)
        (costHeight T c M (N u.1) (n u.1) f u.2)) + M.s * sizeError c (N u.1) < 1 / 8 :=
  let r := (M.s : ℝ)
  let ε := b / (2048*r)
  have pr : 0 < r := o.dim
  have ep : 0 < ε := by unfold ε; positivity
  have gap : excess M.s 0 b r (r*ε) 0 = 1/1024 := by
    change cap M.s 0 ^ 2 + r - 2*r + 2*(r*ε + 0)/b = _
    rw [cap,zero_mul,add_zero,Real.sq_sqrt (Nat.cast_nonneg _)]
    change r + r - 2*r + 2*(r*ε + 0)/b = _
    unfold ε
    field_simp
    ring
  have s : 2 * √(excess M.s 0 b r (r*ε) 0) + r*0 < 1/8 := by
    rw [gap]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/1024 by norm_num)]
  have t : Tendsto (fun u => cap M.s (c.C / √(N u.1))) (onBands Z ξ)
      (𝓝 (cap M.s 0)) :=
    (o.stair_cost.mul_const r).const_add (√r)
  have lim := (((t.pow 2).add o.optimal).sub_const (2*r)).add
    (((o.height.const_add (r*ε)).const_mul 2).div_const b)
  ⟨ε,ep,((lim.sqrt.const_mul 2).add (o.error_limit.const_mul r)).eventually_lt_const s⟩

theorem movement (o : Optimal T c M N n ξ f) (h : RegularSystem H M)
    (zero : ∀ z, Z.pos z < 1/2 → f z = 0) (p : 0 < δ) :
    ∀ᶠ u in onBands Z ξ, ∀ V, MeasurableSet V → V ⊆ test T u.2 (H : Set GalQ) →
      δ ≤ (channel D u.2).real V → ∀ τ : Aut L, (∀ᵐ ω ∂channel D u.2,
        ω ∈ pool (H := H) T u.2 V →
        d2 (τ • sample T c M (N u.1) (n u.1) u.2 ω)
          (sample T c M (N u.1) (n u.1) u.2 ω) ≤ sizeError c (N u.1)) →
        d2 (τ • aggregate T c M (N u.1) (n u.1) f u.2)
          (aggregate T c M (N u.1) (n u.1) f u.2) ≤ 1/8 :=
  let ⟨_,A,qa⟩ := h.catalog T.surjective (1/4) (half_pos p)
  let ⟨_,ep,gap⟩ := o.movement_gap (tolerance_pos (A := Fin A.size) (half_pos p))
  have dev := (o.concentrate h zero).eventually_lt_const ep
  have fix := o.fixed_cells h zero A ep
  have fit := o.all_fit A
  have sel := o.select h p qa
  ((sel.and (fit.and fix)).and ((o.slack.and o.finite_height).and (dev.and gap))).mono
    fun _ e V m sub big τ small =>
      let ⟨a,batch⟩ := e.1.1 V m sub big
      (pack_move e.2.1.1.1 e.2.1.1.2 (e.1.2.1 a) batch e.2.1.2 ep.le sub
        e.2.2.1.le e.1.2.2 τ small).trans e.2.2.2.le

end Optimal
end OrdinaryGeometry.Cosets
end
end

/- WindowTest -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

theorem in_test (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (hz : z ∈ inBand Y F T.galois (1/8) t)
    (p : ω.1 ∈ interval r t) (hs : T.galois (T.θ ω) ∈ subgroup F) :
    ω ∈ test T z (subgroup F : Set GalQ) :=
  have u := band_test T hk hr hz (ω := ω) p rfl hs
  have v := abs_lt.mp u.2
  ⟨u.1,show Y.pos (relative T z ω) ∈ Ico (-1/4) (1/4) from
    by rw [relative_pos]; exact ⟨by linarith [v.1],v.2⟩⟩

theorem test_wide {S : Set GalQ} : test T z S ⊆ wide z :=
  fun ω m => mem_wide T (central_support _ (show relative T z ω ∈ central T.galois S from m))

theorem channel_on {V : Set (PrimePlace L)}
    (m : MeasurableSet V) {S : Set GalQ} (sub : V ⊆ test T z S) :
    (channel P z).restrict V = (weights P).restrict V :=
  by rw [channel_eq,Measure.restrict_restrict m,inter_eq_left.mpr (sub.trans (test_wide T))]

theorem test_real {V : Set (PrimePlace L)}
    (m : MeasurableSet V) {S : Set GalQ} (sub : V ⊆ test T z S) :
    (channel P z).real V = (weights P).real V :=
  by rw [channel_eq,measureReal_restrict_apply m,inter_eq_left.mpr (sub.trans (test_wide T))]

theorem parent_sub (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (hz : z ∈ inBand Y F T.galois (1/8) t) :
    parent T D h r t ⊆ test T z (subgroup F : Set GalQ) :=
  fun ω e => in_test T hk hr hz (ω := ω) e.1 e.2.1

theorem child_sub (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (hz : z ∈ inBand Y F T.galois r t) :
    child T D h k r t ⊆ test T z (subgroup F : Set GalQ) :=
  have q : z ∈ inBand Y F T.galois (1/8) t :=
    ⟨hz.1,hz.2.trans_le ((radius_small hk hr).trans (by norm_num))⟩
  fun ω e => in_test T hk hr q (ω := ω) e.1 e.2.1

theorem window_regular (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g) (r : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ p ∈ interval r t, RegularAt D h p :=
  have co : Tendsto (fun p : Nat.Primes => (p : ℕ)) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
  eventually_interval ((co.eventually (eventually_regular tr hh)).mono fun p hp =>
    hp p.property) r

theorem small_log (hk : 1 ≤ k) (hr : r ≤ 1/(100*k)) {p : Nat.Primes}
    (mem : p ∈ interval r t) : |log p - t| ≤ 1 :=
  (mem_interval.mp mem).le.trans ((radius_small hk hr).trans (by norm_num))

end OrdinaryGeometry.Cosets
end
end

/- Swap -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryReduction

variable {Z : Flow} {ξ : ℕ → ℝ} {P : ℕ × Z → Prop}

def exceptions (ξ : ℕ → ℝ) (P : ℕ × Z → Prop) (i : ℕ) :=
  toMeasurable volume ({z | ¬ P (i,z)} ∩ unitBand Z (ξ i))

theorem exceptions_meas (i) : MeasurableSet (exceptions ξ P i) :=
  measurableSet_toMeasurable _ _

theorem exceptions_eq (i) :
    volume (exceptions ξ P i) = bandMeasure Z ξ i {z | ¬ P (i,z)} :=
  by rw [exceptions,measure_toMeasurable,bandMeasure,Measure.restrict_apply'
    (show MeasurableSet (unitBand Z (ξ i)) from measurableSet_Ico.preimage Z.continuous_pos.measurable)]

theorem exceptions_ne_top (i) : volume (exceptions ξ P i) ≠ ∞ :=
  by rw [exceptions_eq]; exact measure_ne_top _ _

theorem good_off {i : ℕ} {z : Z} (hz : z ∈ unitBand Z (ξ i))
    (ok : z ∉ exceptions ξ P i) : P (i,z) :=
  Classical.byContradiction fun no => ok (subset_toMeasurable volume _ ⟨no,hz⟩)

theorem exceptions_small (h : ∀ᶠ u in onBands Z ξ, P u) :
    Tendsto (fun i => volume.real (exceptions ξ P i)) atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε p =>
    ((typical_eventually _).mp h _ (half_pos p)).mono fun i e =>
      by rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,measureReal_def,
           exceptions_eq]; exact e.trans_lt (half_lt_self p)

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {φ : X → Z}

def hitBad (φ : X → Z) (E : Set Z) (z : Z) (x : X) :=
  E.indicator (fun _ => (1:ℝ)) (z * φ x)

omit [MeasurableSpace X] in
theorem hitBad_nonneg (φ : X → Z) (E : Set Z) (z) (x) : 0 ≤ hitBad φ E z x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem hitBad_bdd (m : Measurable φ) {E} (e : MeasurableSet E) :
    BddReal (Function.uncurry (hitBad φ E)) :=
  ⟨(measurable_const.indicator e).comp (measurable_fst.mul (m.comp measurable_snd)),
    1, fun x => by
      by_cases a : x.1 * φ x.2 ∈ E <;> simp [Function.uncurry,hitBad,a]⟩

theorem hitBad_one {E : Set Z} (m : MeasurableSet E) (fe : volume E ≠ ∞)
    (a : Z) (t : ℝ) :
    (∫ z in unitBand Z t, E.indicator (fun _ => (1:ℝ)) (z*a)) ≤ volume.real E :=
  let S := (fun z => z*a) ⁻¹' E
  have sm : MeasurableSet S := m.preimage (measurable_id.mul measurable_const)
  have f : volume S = volume E := measure_preimage_mul_right volume a E
  have eqWitness (z : Z) : E.indicator (fun _ => (1:ℝ)) (z*a) =
      S.indicator (fun _ => (1:ℝ)) z :=
    by by_cases h : z*a ∈ E <;> simp [S,h]
  by
    simp only [eqWitness]
    rw [setIntegral_indicator sm,setIntegral_const,smul_eq_mul,mul_one,
      measureReal_def,measureReal_def,← f]
    exact ENNReal.toReal_mono (f.trans_ne fe) (measure_mono inter_subset_right)



theorem hitBad_mean (m : Measurable φ) {E} (e : MeasurableSet E) (fe : volume E ≠ ∞)
    {μ : Measure Z} [IsFiniteMeasure μ] {a : ℝ} (k : μ = volume.restrict (unitBand Z a)) :
    (∫ z, ∫ x, hitBad φ E z x ∂ν ∂μ) ≤ ν.real univ * volume.real E :=
  have b : Integrable (Function.uncurry (hitBad φ E)) (μ.prod ν) :=
    (hitBad_bdd m e).integrable
  have t : ∀ x, (∫ z, hitBad φ E z x ∂μ) ≤ volume.real E :=
    fun x => by rw [k]; exact hitBad_one e fe (φ x) a
  by
    rw [integral_integral_swap b]
    exact (integral_mono b.integral_prod_right (integrable_const _) t).trans_eq
      (by rw [integral_const,smul_eq_mul])

theorem typical_swap (m : Measurable φ) (h : ∀ᶠ u in onBands Z ξ, P u)
    (ρ : ℕ → ℝ) (ν : ℕ → Measure X) [∀ i, IsFiniteMeasure (ν i)]
    (B : ℝ) (b : ∀ i, (ν i).real univ ≤ B) :
    Tendsto (fun u => ∫ x, hitBad φ (exceptions ξ P u.1) u.2 x ∂ν u.1)
      (onBands Z ρ) (𝓝 0) :=
  let f (i : ℕ) (z : Z) := ∫ x, hitBad φ (exceptions ξ P i) z x ∂ν i
  have pos (i z) : 0 ≤ f i z := integral_nonneg (fun _ => hitBad_nonneg ..)
  have int (i) : Integrable (f i) (bandMeasure Z ρ i) :=
    (show Integrable (Function.uncurry (hitBad φ (exceptions ξ P i)))
      ((bandMeasure Z ρ i).prod (ν i)) from (hitBad_bdd m (exceptions_meas _)).integrable).integral_prod_left
  have lt : Tendsto (fun i => B * volume.real (exceptions ξ P i)) atTop (𝓝 0) :=
    by simpa using (exceptions_small h).const_mul B
  have lim (δ : ℝ) (p : 0 < δ) :
      ∀ᶠ i in atTop, ∫ z, f i z ∂bandMeasure Z ρ i ≤ δ :=
    (lt.eventually_lt_const p).mono fun i ee =>
      (hitBad_mean m (exceptions_meas _) (exceptions_ne_top i) (a := ρ i)
        (ν := ν i) (μ := bandMeasure Z ρ i) rfl).trans
          ((mul_le_mul_of_nonneg_right (b i) measureReal_nonneg).trans ee.le)
  Metric.tendsto_nhds.mpr fun ε p =>
    (typical_markov _ (f := f) (.of_forall fun i => .of_forall (pos i)) (.of_forall int) lim p).mono
      fun u e => by rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos u.1 u.2)]; exact e

end OrdinaryReduction
end
end

/- ParentMark -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {R : Digits L 101} (c : Lead R) {s : ℕ}
    (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin s) ℤ_[101] (lattice (kernelFunction D h)))
    {N n : ℕ} {p : ℕ}

theorem sample_move (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (hz : z ∈ inBand Y F T.galois (1/8) (k*t))
    (reg : ∀ q ∈ interval r (k*t), RegularAt D h q)
    (ht : 0 ≤ t) (scale : Grid.size t = N) (big : 3 ≤ N)
    (jn : n = ratio g h k * N) (sl : N + (adjusted (system tr hh b)).slack ≤ n)
    (bound : (p : ℝ) ≤ 101^(3*N))
    {m : Controls 101 → ℕ} (hm : Finitary m) (small : ∀ u, m u < p^k) :
    ∀ᵐ ω ∂channel P z, ω ∈ pool (H := subgroup F) T z (parent T D h r (k*t)) →
      d2 (R.gate (push 0 n (shiftColumn (adjusted (system tr hh b)) (T.galois z) m)) •
        sample T c (system tr hh b) N n z ω) (sample T c (system tr hh b) N n z ω) ≤
          sizeError c N :=
  have frob : ∀ᵐ ω ∂channel P z, IsFrobMod ω.1 (T.galois (T.θ ω)) :=
    by rw [channel_eq]; exact ae_restrict_of_ae (ae_frob T)
  frob.mono fun ω hf e =>
    have step (u) : dist (fracPow n (m u • entry (adjusted (system tr hh b))
        (T.galois (relative T z ω)) (T.galois z))) 0 ≤ ((101 : ℝ)^N)⁻¹ :=
      e.elim
        (fun a =>
          have up := (prime_bounds ht scale big hk ω.1.property.pos (small_log hk hr a.1)).2
          by
            rw [relative,map_mul,map_inv,jn]
            exact gate_parent tr hh b ω.1.property (reg ω.1 a.1) hf a.2 (small u)
              bound up (T.galois z))
        (fun a => by
          have out : T.galois (relative T z ω) ∉ subgroup F := a.1
          rw [off_block tr hh b out hz.1,smul_zero,map_zero,dist_self]
          positivity)
    gate_bound c (adjusted (system tr hh b)) (T.galois (relative T z ω)) (T.galois z)
      (by omega) sl hm (δ := 0) (.const _) step

def GateGood (T : Tower P Y) (c : Lead R) (M : Coefs 101) (N n k : ℕ)
    (f : Y → ℝ) (z : Y) : Prop :=
  ∀ p : ℕ, (p : ℝ) ≤ 101^(3*N) →
    ∀ m : Controls 101 → ℕ, Finitary m → (∀ u, m u < p^k) →
      d2 (R.gate (push 0 n (shiftColumn (adjusted M) (T.galois z) m)) •
        aggregate T c M N n f z) (aggregate T c M N n f z) ≤ 1/8

end OrdinaryGeometry.Cosets
end
end

/- ParentRigidity -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {R : Digits L 101} (c : Lead R) {s : ℕ}
    (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin s) ℤ_[101] (lattice (kernelFunction D h)))
    {N n : ℕ → ℕ} {u : ℕ → ℝ} {f : Y → ℝ} {ξ : ℕ → ℝ}

theorem late_multiple (hk : 1 ≤ k) (late : Tendsto u atTop atTop) :
    Tendsto (fun i => (k : ℝ) * u i) atTop atTop :=
  tendsto_atTop_mono' _ ((late.eventually_ge_atTop 0).mono fun _ e =>
    le_mul_of_one_le_left e (Nat.one_le_cast.mpr hk)) late

variable [Averaging L]

theorem parent_rigidity (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (hM : RegularSystem (subgroup F) (system tr hh b))
    (o : Optimal T c (system tr hh b) N n ξ f) (zero : ∀ z, Y.pos z < 1/2 → f z = 0)
    (late : Tendsto u atTop atTop) (scale : ∀ i, Grid.size (u i) = N i)
    (jn : ∀ i, n i = ratio g h k * N i)
    {δ : ℝ} (pδ : 0 < δ)
    (mass : ∀ᶠ i in atTop, δ ≤ Z.primes.mass r (Z.primes.integral h 1) (k*u i)) :
    ∀ᶠ v in onBands Y ξ, v.2 ∈ inBand Y F T.galois (1/8) (k*u v.1) →
      GateGood T c (system tr hh b) (N v.1) (n v.1) k f v.2 :=
  have lt := late_multiple hk late
  have pm := lt.eventually (parent_mass T tr hh r)
  have reg := lt.eventually (window_regular tr hh r)
  have joint := (late.eventually_ge_atTop 0).and
    ((o.grow.eventually_ge_atTop 3).and (reg.and (pm.and mass)))
  have l := (typical_fst (bandMeasure Y ξ)).eventually joint
  (l.and (o.slack.and (o.movement hM zero pδ))).mono fun v e hz _ bound _ hm sm =>
    have sub := parent_sub T (D := D) (h := h) hk hr hz
    have m := measurable_parent T D h r (k*u v.1)
    have bnd : δ ≤ (channel P v.2).real (parent T D h r (k*u v.1)) :=
      (e.1.2.2.2.2.trans_eq e.1.2.2.2.1.symm).trans_eq (test_real T m sub).symm
    e.2.2 _ m sub bnd _ (sample_move T c tr hh b hk hr hz e.1.2.2.1 e.1.1
      (scale v.1) e.1.2.1 (jn v.1) e.2.1.2 bound hm sm)

end OrdinaryGeometry.Cosets
end
end

/- MainSupport -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)


open OrdinaryReduction
open OrdinaryGeometry.Frames

open BesselInequality
variable {N n : ℕ} [Averaging L]

theorem aggregate_ignore (k : Step T.galois M f)
    (p : 0 < N) (hs : N + (adjusted M).slack ≤ n) (z : Z)
    (v : L.Place) (a : ℝ) :
    Ignores R univ (response v a (aggregate T c M N n f z)) :=
  have m := weighed_marked c (adjusted M) T.galois k p hs
  have on : (aggregate T c M N n f z).In (On (R.site ''
      ((block 0 (adjusted M).s 0 n : Set Digit) ∪ Sum.inr '' ∅)) ·) :=
    T.on_avg m 0 z fun x =>
      (c.on_mark N n ((adjusted M).form 0 (T.galois x))
        (δ := 0) (S := ∅) (fun _ _ _ => rfl)).smul (isLat_class _) _
  ignores_of_on v a on (Set.disjoint_left.mpr fun _ e q => by
    obtain ⟨i,_,rfl⟩ := q
    simp at e)

theorem aggregate_bound (k : Step T.galois M f)
    (p : 0 < N) (hs : N + (adjusted M).slack ≤ n) (z : Z) :
    ‖aggregate T c M N n f z‖ ≤ T.total f z :=
  (T.norm_avg_le (weighed_marked c (adjusted M) T.galois k p hs) 0 z).trans
    (integral_mono_of_nonneg (.of_forall fun _ => Flag.norm_nonneg _)
      (integrable_step T k z) (.of_forall fun _ => weighed_norm c _ _ k N n _))

theorem uniform_aggregate {ξ : ℕ → ℝ} (k : Step T.galois M f)
    (late : Tendsto ξ atTop atTop) {B : ℝ} (b : (∫ z, f z) < B) :
    ∀ᶠ i in atTop, ∀ z ∈ unitBand Z (ξ i), ∀ N n : ℕ, 0 < N →
      N + (adjusted M).slack ≤ n → ‖aggregate T c M N n f z‖ ≤ B :=
  have t := (T.tendsto_total k.confined k.cont).eventually_lt_const b
  (uniform_band Z ξ late t).mono fun _ e z hz _ _ p hs =>
    (aggregate_bound T c k p hs z).trans (e z hz).le

end OrdinaryGeometry.Cosets
end
end

/- Exchange -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {R : Digits L 101} (c : Lead R) {s : ℕ}
    (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin s) ℤ_[101] (lattice (kernelFunction D h)))
    {N n : ℕ} {p : ℕ} {C : ℝ} {M : Coefs 101} {f : Y → ℝ} {E : Set Y}

open BesselInequality

def jump (k : ℕ) (ω : PrimePlace L) := T.θ ω ^ (k-1)

def fee (k : ℕ) (C : ℝ) (E : Set Y) (z : Y) (ω : PrimePlace L) :=
  2*C * hitBad (jump T k) E z ω

theorem price {z : Y} (bound : (p : ℝ) ≤ 101^(3*N))
    (norm : ‖aggregate T c M N n f (z * jump T k ω)‖ ≤ C)
    (ok : z * jump T k ω ∉ E → GateGood T c M N n k f (z * jump T k ω))
    (m : Controls 101 → ℕ) (hm : Finitary m) (small : ∀ u, m u < p^k) :
    d2 (R.gate (push 0 n (shiftColumn (adjusted M) (T.galois (z * jump T k ω)) m)) •
      aggregate T c M N n f (z * jump T k ω))
      (aggregate T c M N n f (z * jump T k ω)) ≤ 1/8 + fee T k C E z ω :=
  by
    unfold fee hitBad
    by_cases hz : z * jump T k ω ∈ E
    · rw [indicator_of_mem hz,mul_one]
      apply (d2_le_norm_add ..).trans
      rw [norm_aut]
      linarith
    · rw [indicator_of_notMem hz,mul_zero,add_zero]
      exact ok hz p bound m hm small

variable [Averaging L]

theorem exchange (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (reg : ∀ q ∈ interval r t, RegularAt D h q)
    (ht : 0 ≤ t) (scale : Grid.size t = N) (big : 3 ≤ N)
    (jn : n = ratio g h k * N) (sl : N + (adjusted (system tr hh b)).slack ≤ n)
    (step : Step T.galois (system tr hh b) f) (pc : 0 ≤ C)
    (norm : ‖aggregate T c (system tr hh b) N n f (z * jump T k ω)‖ ≤ C)
    (ok : z * jump T k ω ∉ E → GateGood T c (system tr hh b) N n k f (z * jump T k ω))
    (mem : ω ∈ child T D h k r t) (hf : IsFrobMod ω.1 (T.galois (T.θ ω)))
    (ha : 0 < markOrder P (charges z) (exp (Y.pos z - 0)) ω) {B' : ℝ} (hb : 0 < B') :
    signal T c (system tr hh b) N n z (aggregate T c (system tr hh b) N n f z) ω ≤
    C * (slack c N 0 + sizeError c N) + (1/8 + fee T k C E z ω) +
      rampDist ω.2 B' (aggregate T c (system tr hh b) N n f z)
        (aggregate T c (system tr hh b) N n f (z * jump T k ω)) :=
  have bt := child_bounds ht scale big ω.1.property.pos (small_log hk hr mem.1)
  have p : 0 < N := by omega
  have cov := gate_child tr hh b ω.1.property (reg ω.1 mem.1) hf mem.2 hk p
    bt.1 bt.2 (T.galois z)
  have move := price T c bt.2 norm ok
  have eqWitness : T.galois (relative T z ω) = T.galois (T.θ ω) * (T.galois z)⁻¹ :=
    by rw [relative,map_mul,map_inv]
  have ej : T.galois (z * jump T k ω) = T.galois z * T.galois (T.θ ω)^(k-1) :=
    by rw [jump,map_mul,map_pow]
  by
    rw [← eqWitness,← ej,← jn] at cov
    exact hidden_child c (adjusted (system tr hh b)) ω.2 pc norm
      (aggregate_ignore T c step p sl _ _) _ _ p sl cov move ha hb

end OrdinaryGeometry.Cosets
end
end

/- RampIntegral -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)


open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ}

theorem step_bound (h : Step T.galois M f) :
    ∃ B, ∀ z, T.total f z ≤ B :=
  let ⟨C,t⟩ := h.bound.bounded
  have p := (abs_nonneg _).trans (t 1)
  ⟨log 4 * exp (2*2) * C,fun z =>
    let U := localLabels T (Z.pos z)
    have mem (ω) (nz : f (relative T z ω) ≠ 0) : ω ∈ U :=
      ⟨mem_interval.mpr ((show |log ω.1 - Z.pos z| ≤ 1 from
        by rw [← relative_pos T]; exact h.support _ nz).trans_lt (by norm_num)),mem_univ _⟩
    letI : IsFiniteMeasure ((weights D).restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (local_labels_finite T _).lt_top⟩
    have eqWitness : T.total f z = ∫ ω in U, f (relative T z ω) ∂weights D :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω no =>
        Classical.byContradiction fun e => no (mem ω e))).symm
    calc
      _ = _ := eqWitness
      _ ≤ ∫ _ in U, C ∂weights D :=
        integral_mono (integrable_step T h z).integrableOn (integrable_const _)
          fun _ => le_of_abs_le (t _)
      _ ≤ _ := by
        rw [setIntegral_const,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (local_labels_bound T _) p⟩

theorem aggregate_bdd [Averaging L] (h : Step T.galois M f) (p : 0 < N)
    (hs : N + (adjusted M).slack ≤ n) : BddFlags (aggregate T c M N n f) :=
  let ⟨B,t⟩ := step_bound T h
  ⟨avg_measurable T (weighed_marked c _ _ h p hs),B,fun z =>
    (norm_le_total T c (adjusted M) h p hs z).trans (t z)⟩

def toll (D : PrimeDivisors L Nat.Primes) (a : ℝ) (z : Z) :=
  D.thick a (Z.pos z - 0)

theorem toll_meas (D : PrimeDivisors L Nat.Primes) (a : ℝ) :
    Measurable (Function.uncurry (toll (Z := Z) D a)) :=
  have m : Measurable (fun ω : PrimePlace L => D.ord ω.1 ω.2) :=
    measurable_from_prod_countable_right fun p => Places.measurable_order (D.div p)
  have f : Measurable (fun ω : PrimePlace L => a * log ω.1) :=
    (Measurable.of_discrete (f := fun p : Nat.Primes => a * log p)).comp measurable_fst
  ((f.comp measurable_snd).mul
    (((Z.continuous_pos.measurable.comp measurable_fst).sub measurable_const).exp)).mul
      (m.comp measurable_snd)

def tollDist (k : ℕ) (a : ℝ) (Y : Z → L.SubspaceFlag) (z : Z) (ω : PrimePlace L) :=
  rampDist ω.2 (toll D a z ω) (Y z) (Y (z * T.θ ω ^ k))

theorem tollDist_bdd (k : ℕ) (a : ℝ) {Y : Z → L.SubspaceFlag} (m : BddFlags Y) :
    BddReal (Function.uncurry (tollDist T k a Y)) :=
  (m.comp measurable_fst).rampDist
    (m.comp (measurable_fst.mul ((T.measurable_θ.comp measurable_snd).pow_const k)))
      measurable_snd.snd (toll_meas D a)

theorem toll_pos (D : PrimeDivisors L Nat.Primes) {a : ℝ} (p : 0 < a) (z : Z) :
    ∀ᵐ ω ∂weights D, 0 < toll D a z ω :=
  by
    rw [ae_iff]
    simp only [weights, Measure.sum_apply_of_countable, Measure.smul_apply,
      (measurableEmbedding_prodMk_left _).map_apply]
    exact ENNReal.tsum_eq_zero.mpr fun q =>
      mul_eq_zero_of_right _ (ae_iff.mp ((ae_order_pos D q).mono fun v e =>
        mul_pos (mul_pos (mul_pos p (log_prime_pos q)) (exp_pos _)) e))

end OrdinaryGeometry.Cosets
end
end

/- WindowMean -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)


open OrdinaryReduction
open OrdinaryGeometry.Frames

variable {N n : ℕ}

theorem window_load (D : PrimeDivisors L Nat.Primes) (t : ℝ) :
    window D 1 t = loads D (Marks.weights 1 t) :=
  by
    ext S
    rw [Integers.window_apply, loads, Marks.support_weights, Measure.finsetSum_apply]
    exact Finset.sum_congr rfl fun p h => by
      rw [Marks.weights_of_mem h, Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]
      rfl

theorem integrate_window {t : ℝ} {w : PrimePlace L → ℝ} (h : Integrable w (window D 1 t)) :
    ∫ ω, w ω ∂window D 1 t =
      ∑ p ∈ primesIn 1 t, log p / p * ∫ v, w (p,v) ∂placesOver D p :=
  by
    rw [window_load] at h ⊢
    rw [integral_loads (Marks.weights_nonneg _ _) Marks.support_weights.le h]
    exact Finset.sum_congr rfl fun _ m => by rw [Marks.weights_of_mem m]

theorem integrate_band {μ : Measure Z} [IsFiniteMeasure μ] {t B : ℝ} (pB : 0 ≤ B)
    {w : Z → PrimePlace L → ℝ} (h : BddReal (Function.uncurry w))
    (thin : ∀ p ∈ primesIn 1 t, (∫ z, ∫ v, w z (p,v) ∂placesOver D p ∂μ) ≤ B) :
    (∫ z, ∫ ω, w z ω ∂window D 1 t ∂μ) ≤ log 4 * exp 1 * B :=
  have m (z) : Integrable (w z) (window D 1 t) :=
    (h.comp (measurable_const.prodMk measurable_id)).integrable
  have int (p : Nat.Primes) :
      Integrable (fun z => ∫ v, w z (p,v) ∂placesOver D p) μ :=
    have b : BddReal (fun x : Z × L.Place => w x.1 (p,x.2)) :=
      h.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    (show Integrable _ (μ.prod (placesOver D p)) from b.integrable).integral_prod_left
  have le (p : Nat.Primes) (x : p ∈ primesIn 1 t) :
      (∫ z, log p / p * (∫ v, w z (p,v) ∂placesOver D p) ∂μ) ≤ log p / p * B :=
    by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (thin p x) (weight_pos p).le
  by
    simp_rw [fun z => integrate_window (m z)]
    rw [integral_finsetSum _ (fun p _ => (int p).const_mul _)]
    refine (Finset.sum_le_sum le).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_primesIn_le 1 t) pB

theorem tame_windows (M : Coefs 101) :
    ∀ᶠ t : ℝ in atTop, ∀ p ∈ primesIn 1 t, ∀ n : ℕ, inertia p ≤ M.level n :=
  have co : Tendsto (fun p : Nat.Primes => (p : ℕ)) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
  eventually_primesIn ((co.eventually M.unramified).mono fun p e n σ m =>
    M.mem_level_of_act n (e p.property σ m)) 1

end OrdinaryGeometry.Cosets
end
end

/- ThinEstimate -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)


open OrdinaryReduction
open OrdinaryGeometry.Frames

open OrdinaryReduction.Grid
variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {ν : ℕ → Measure (PrimePlace L)}
    [∀ i, IsFiniteMeasure (ν i)]

def tollScale (n C : ℕ) := (((n^2 : ℕ) : ℝ)^C)⁻¹

theorem tollScale_pos {n : ℕ} (p : 0 < n) (C : ℕ) : 0 < tollScale n C :=
  by unfold tollScale; positivity

theorem restrict_mean {μ : Measure (PrimePlace L)} [IsFiniteMeasure μ] {t B : ℝ}
    (dom : μ ≤ window D 1 t) (pB : 0 ≤ B)
    {w : Z → PrimePlace L → ℝ} (h : BddReal (Function.uncurry w)) (pos : ∀ z ω, 0 ≤ w z ω)
    (thin : ∀ p ∈ primesIn 1 t,
      (∫ z in unitBand Z t, ∫ v, w z (p,v) ∂placesOver D p) ≤ B) :
    (∫ z in unitBand Z t, ∫ ω, w z ω ∂μ) ≤ log 4 * exp 1 * B :=
  let α : Measure Z := volume.restrict (unitBand Z t)
  letI : IsFiniteMeasure α := ⟨by rw [Measure.restrict_apply_univ,band_volume]; simp⟩
  have cmp (z) : (∫ ω, w z ω ∂μ) ≤ ∫ ω, w z ω ∂window D 1 t :=
    integral_mono_measure dom (.of_forall (pos z))
      (h.comp (measurable_const.prodMk measurable_id)).integrable
  have int (v : Measure (PrimePlace L)) [IsFiniteMeasure v] :
      Integrable (fun z => ∫ ω, w z ω ∂v) α :=
    (show Integrable (Function.uncurry w) (α.prod v) from h.integrable).integral_prod_left
  (integral_mono (int _) (int _) cmp).trans (integrate_band (μ := α) pB h thin)

variable [Averaging L] [Values T]

theorem thin_estimate (k : ℕ) (h : Step T.galois M f)
    (grow : Tendsto N atTop atTop) (gn : Tendsto n atTop atTop)
    (le : ∀ i, 10*N i ≤ n i)
    (late : Tendsto ξ atTop atTop) (far : ∀ᶠ i in atTop, log ((n i ^ 2 : ℕ) : ℝ) ^ 2 ≤ ξ i)
    (dom : ∀ i, ν i ≤ window D 1 (ξ i)) :
    ∃ C : ℕ, ∀ᶠ i in atTop,
      (∫ z, ∫ ω, tollDist T k (tollScale (n i) C)
        (aggregate T c M (N i) (n i) f) z ω ∂ν i ∂bandMeasure Z ξ i) ≤
          log 4 * exp 1 * ((n i ^ 2 : ℕ) : ℝ)⁻¹ :=
  let ⟨C,thin⟩ := Values.thin (T := T) 1
  have pos := grow.eventually_gt_atTop 0
  have range := gn.eventually (adjusted M).eventually_slack
  have regular := late.eventually (tame_windows (adjusted M))
  have ok := (square_grow gn).eventually thin
  have fine := gn.eventually (h.fine T c)
  ⟨C,(((pos.and range).and fine).and (ok.and (far.and regular))).mono fun i e =>
    have p := e.1.1.1
    have hs := e.1.1.2 _ (le i)
    have m := aggregate_bdd T c h p hs
    have fi := e.1.2 _ p (le i)
    restrict_mean (dom i) (by positivity)
      (tollDist_bdd T k _ m) (fun _ _ => rampDist_nonneg ..)
      (fun q hq => by
        have u := e.2.1 _ _ fi 0 (ξ i) e.2.2.1 q (e.2.2.2 q hq _) k
        rw [pow_one] at u
        exact u)⟩

end OrdinaryGeometry.Cosets
end
end

/- ThinLimit -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag Filter Set MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {Z : Flow} {γ : Z →ₜ* GalQ} {M : Coefs 101} {f g : Z → ℝ}

open GaussianFoundations.Integers OrdinaryReduction.PrimeData

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
    (T : Tower D Z) {R : Digits L 101} (c : Lead R)


open OrdinaryReduction
open OrdinaryGeometry.Frames

open OrdinaryReduction.Grid
variable {N n : ℕ → ℕ} {ξ : ℕ → ℝ} {ν : ℕ → Measure (PrimePlace L)}
    [∀ i, IsFiniteMeasure (ν i)]

variable [Averaging L] [Values T]

theorem thin_limit (k : ℕ) (h : Step T.galois M f)
    (grow : Tendsto N atTop atTop) (gn : Tendsto n atTop atTop)
    (le : ∀ i, 10*N i ≤ n i)
    (late : Tendsto ξ atTop atTop) (far : ∀ᶠ i in atTop, log ((n i ^ 2 : ℕ) : ℝ) ^ 2 ≤ ξ i)
    (dom : ∀ i, ν i ≤ window D 1 (ξ i)) :
    ∃ C : ℕ, Tendsto (fun u =>
      ∫ ω, tollDist T k (tollScale (n u.1) C)
        (aggregate T c M (N u.1) (n u.1) f) u.2 ω ∂ν u.1)
          (onBands Z ξ) (𝓝 0) :=
  let ⟨C,est⟩ := thin_estimate T c k h grow gn le late far dom
  let d (i : ℕ) := tollDist T k (tollScale (n i) C) (aggregate T c M (N i) (n i) f)
  let v (i : ℕ) (z : Z) := ∫ ω, d i z ω ∂ν i
  have pos (i z) : 0 ≤ v i z := integral_nonneg fun _ => rampDist_nonneg ..
  have int : ∀ᶠ i in atTop, Integrable (v i) (bandMeasure Z ξ i) :=
    ((grow.eventually_gt_atTop 0).and (gn.eventually (adjusted M).eventually_slack)).mono
      fun i e =>
        have b : BddReal (Function.uncurry (d i)) :=
          tollDist_bdd T _ _ (aggregate_bdd T c h e.1 (e.2 _ (le i)))
        (show Integrable (Function.uncurry (d i)) ((bandMeasure Z ξ i).prod (ν i))
          from b.integrable).integral_prod_left
  have lt : Tendsto (fun i => log 4 * exp 1 * ((n i ^ 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    by
      simpa using ((tendsto_natCast_atTop_atTop.comp (square_grow gn)).inv_tendsto_atTop.const_mul
        (log 4 * exp 1))
  have small (δ : ℝ) (p : 0 < δ) :
      ∀ᶠ i in atTop, (∫ z, v i z ∂bandMeasure Z ξ i) ≤ δ :=
    (est.and (lt.eventually_lt_const p)).mono fun _ e => e.1.trans e.2.le
  ⟨C,Metric.tendsto_nhds.mpr fun ε p =>
    (typical_markov _ (f := v) (.of_forall fun i => .of_forall (pos i)) int small p).mono
      fun u e => by rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos u.1 u.2)]; exact e⟩

end OrdinaryGeometry.Cosets
end
end

/- SelectedMeasure -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {u : ℕ → ℝ} {ξ : ℕ → ℝ}

def selectedMeasure (D : Lattice.Data B g) (h k : ℕ) (r t : ℝ) :=
  (weights P).restrict (child T D h k r t)

instance selected_finite (D : Lattice.Data B g) (h k : ℕ) (r t : ℝ) :
    IsFiniteMeasure (selectedMeasure T D h k r t) :=
  ⟨by
    rw [selectedMeasure,Measure.restrict_apply_univ]
    exact (label_finite T r t _).lt_top⟩

theorem selected_le (hk : 1 ≤ k) (hr : r ≤ 1/(100*k)) :
    selectedMeasure T D h k r t ≤ window P 1 (t - 1/2) :=
  have bound := radius_small hk hr
  by
    rw [selectedMeasure,window_spec]
    apply Measure.restrict_mono_set
    intro ω e
    have m := abs_lt.mp (mem_interval.mp e.1)
    exact ⟨by linarith [m.1],by linarith [m.2]⟩

theorem selected_total (hk : 1 ≤ k) (hr : r ≤ 1/(100*k)) :
    (selectedMeasure T D h k r t).real univ ≤ log 4 * exp (2*2) :=
  have inc : child T D h k r t ⊆ localLabels T t :=
    fun _ e => ⟨mem_interval.mpr ((small_log hk hr e.1).trans_lt (by norm_num)),mem_univ _⟩
  by
    rw [selectedMeasure,measureReal_restrict_apply_univ]
    exact (measureReal_mono inc (local_labels_finite T t)).trans (local_labels_bound T t)

theorem selected_identity (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (late : Tendsto u atTop atTop) (r : ℝ) (k : ℕ) :
    ∀ᶠ i in atTop, (selectedMeasure T D h k r (u i)).real univ =
      Z.primes.mass r (Z.primes.integral h k)ᶜ (u i) :=
  (late.eventually (child_mass T tr hh r k)).mono fun _ e =>
    (measureReal_restrict_apply_univ _).trans e

theorem jump_meas (k : ℕ) : Measurable (jump T k) :=
  T.measurable_θ.pow_const _

theorem fee_limit (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    {Q : ℕ × Y → Prop} (hq : ∀ᶠ v in onBands Y ξ, Q v)
    (u ρ : ℕ → ℝ) (C : ℝ) :
    Tendsto (fun v =>
      ∫ ω, fee T k C (exceptions ξ Q v.1) v.2 ω ∂selectedMeasure T D h k r (u v.1))
        (onBands Y ρ) (𝓝 0) :=
  have t := typical_swap (jump_meas T k) hq ρ (fun i => selectedMeasure T D h k r (u i))
    (log 4 * exp (2*2)) (fun _ => selected_total T hk hr)
  by simpa only [fee,integral_const_mul,mul_zero] using t.const_mul (2*C)

theorem fee_int {μ : Measure (PrimePlace L)} [IsFiniteMeasure μ] {E : Set Y}
    (m : MeasurableSet E) (C : ℝ) (k : ℕ) (z : Y) :
    Integrable (fee T k C E z) μ :=
  ((hitBad_bdd (jump_meas T k) m).comp
    (measurable_const.prodMk measurable_id)).integrable.const_mul _

end OrdinaryGeometry.Cosets
end
end

/- ExtendProbe -/
section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace OrdinaryReduction

variable {X : Type} [MeasurableSpace X] {ν : ℕ → Measure X}
    [∀ i, IsFiniteMeasure (ν i)] {w : ℕ → ℝ}

structure Matched (ν : Measure X) (r m d : X → ℝ) (e : ℝ) : Prop where
  intR : Integrable r ν
  intM : Integrable m ν
  intD : Integrable d ν
  exchange : ∀ᵐ x ∂ν, r x ≤ 1/2 + m x + d x
  bounded : (∫ x, |r x - 1| ∂ν) ≤ e
  posM : ∀ x, 0 ≤ m x
  posD : ∀ x, 0 ≤ d x

theorem Probe.extend (x₀ : X) (hw : ∀ i, 0 ≤ w i)
    {r m d : ℕ → X → ℝ} {e : ℕ → ℝ}
    (ok : ∀ᶠ i in atTop, (ν i).real univ = w i ∧ Matched (ν i) (r i) (m i) (d i) (e i))
    (lim : Tendsto (fun i => (e i + ∫ x, m i x ∂ν i) + ∫ x, d i x ∂ν i) atTop (𝓝 0)) :
    Nonempty (Probe X w) :=
  let ⟨j,h⟩ := eventually_atTop.mp ok
  let v (i) := if j ≤ i then ν i else ENNReal.ofReal (w i) • Measure.dirac x₀
  let a (f : ℕ → X → ℝ) (i) := if j ≤ i then f i else (0 : X → ℝ)
  have fin (i) : IsFiniteMeasure (v i) := by
    unfold v
    split
    · infer_instance
    · exact ⟨by simp [Measure.smul_apply]⟩
  have mass (i) : (v i).real univ = 1 * w i :=
    by
      rw [one_mul]
      unfold v
      split
      · exact (h i ‹_›).1
      · simp [measureReal_def,hw]
  have int {f : ℕ → X → ℝ} (t : ∀ i, j ≤ i → Integrable (f i) (ν i)) (i) :
      Integrable (a f i) (v i) :=
    by
      by_cases k : j ≤ i
      · simpa only [a,v,ite_eq_left k] using t i k
      · simp [a,v,k]
  have cmp (i) (p : j ≤ i) :
      0 ≤ e i ∧ 0 ≤ (∫ x, m i x ∂ν i) ∧ 0 ≤ (∫ x, d i x ∂ν i) :=
    let t := (h i p).2
    ⟨(integral_nonneg (fun _ => abs_nonneg _)).trans t.bounded,
      integral_nonneg t.posM,integral_nonneg t.posD⟩
  have squeeze (g : ℕ → ℝ)
      (s : ∀ i, j ≤ i → 0 ≤ g i ∧ g i ≤ (e i + ∫ x, m i x ∂ν i) + ∫ x, d i x ∂ν i) :
      Tendsto g atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      ((eventually_ge_atTop j).mono fun i p => (s i p).1)
      ((eventually_ge_atTop j).mono fun i p => (s i p).2)
  ⟨v,fin,1,one_pos,mass,a r,a m,a d,
    int (fun i p => (h i p).2.intR),int (fun i p => (h i p).2.intM),
    int (fun i p => (h i p).2.intD),
    (eventually_ge_atTop j).mono fun i p => by
      simpa only [v,a,ite_eq_left p] using (h i p).2.exchange,
    squeeze _ fun i p => by
      simp only [v,a,ite_eq_left p]
      exact ⟨integral_nonneg (fun _ => abs_nonneg _),
        (h i p).2.bounded.trans ((le_add_of_nonneg_right (cmp i p).2.1).trans
          (le_add_of_nonneg_right (cmp i p).2.2))⟩,
    squeeze _ fun i p => by
      simp only [v,a,ite_eq_left p]
      exact ⟨(cmp i p).2.1,(le_add_of_nonneg_left (cmp i p).1).trans
        (le_add_of_nonneg_right (cmp i p).2.2)⟩,
    squeeze _ fun i p => by
      simp only [v,a,ite_eq_left p]
      exact ⟨(cmp i p).2.2,le_add_of_nonneg_left (add_nonneg (cmp i p).1 (cmp i p).2.1)⟩⟩

end OrdinaryReduction
end
end

/- ChooseProbe -/
section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace OrdinaryReduction

variable {X : Type} [MeasurableSpace X] {ν : ℕ → Measure X}
    [∀ i, IsFiniteMeasure (ν i)] {w : ℕ → ℝ}

variable {Y : Type} [MeasurableSpace Y] [Nonempty Y]
    {μ : ℕ → Measure Y} [∀ i, IsFiniteMeasure (μ i)]

theorem Probe.select (x₀ : X) (hw : ∀ i, 0 ≤ w i)
    (norm : ∀ᶠ i in atTop, (ν i).real univ = w i)
    {A : ℕ → Set Y} {δ : ℝ} (p : 0 < δ)
    (pos : ∀ᶠ i in atTop, δ ≤ (μ i).real (A i))
    (r m d : ℕ × Y → X → ℝ) (e : ℕ × Y → ℝ)
    (ok : ∀ᶠ i in atTop, ∀ z ∈ A i, Matched (ν i) (r (i,z)) (m (i,z)) (d (i,z)) (e (i,z)))
    (err : Tendsto e (typical μ) (𝓝 0))
    (fee : Tendsto (fun u => ∫ x, m u x ∂ν u.1) (typical μ) (𝓝 0))
    (gap : Tendsto (fun u => ∫ x, d u x ∂ν u.1) (typical μ) (𝓝 0)) :
    Nonempty (Probe X w) :=
  have t := (err.add fee).add gap
  have lim : Tendsto (fun u => (e u + ∫ x, m u x ∂ν u.1) + ∫ x, d u x ∂ν u.1)
      (typical μ) (𝓝 0) := by simpa only [add_zero] using t
  let ⟨z,hz,small⟩ := select_typical (P := fun _ => True) (.of_forall fun _ => trivial)
    p pos lim
  Probe.extend x₀ hw (ν := ν) (r := fun i => r (i,z i)) (m := fun i => m (i,z i))
    (d := fun i => d (i,z i)) (e := fun i => e (i,z i))
    (norm.and ((ok.and hz).mono fun _ q => q.1 _ q.2.1)) small

end OrdinaryReduction
end
end

/- LateGrid -/
section
open Real Filter
noncomputable section
namespace OrdinaryReduction.Grid

variable {u : ℕ → ℝ} {K k : ℕ}

theorem log_late (late : Tendsto u atTop atTop) (big : 10 ≤ K) :
    ∀ᶠ i in atTop, log (((K * size (u i))^2 : ℕ) : ℝ) ^ 2 ≤ u i - 1/2 :=
  have grow := size_tendsto.comp late
  have far := (scale_grow grow big).eventually cal_far
  (far.and ((grow.eventually_ge_atTop K).and (late.eventually_ge_atTop 0))).mono fun i e =>
    have l := (size_bounds e.2.2 (N := size (u i)) rfl).1
    have le : K ≤ size (u i) := e.2.1
    have up : √((K*size (u i) : ℕ) : ℝ) ≤ size (u i) :=
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by
        rw [sq,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (Nat.cast_nonneg _)⟩
    have p : 10 ≤ (size (u i) : ℝ) := by exact_mod_cast big.trans le
    e.1.trans (up.trans (by linarith [mul_le_mul_of_nonneg_left log_lower (Nat.cast_nonneg (size (u i)))]))

theorem log_late_mul (late : Tendsto u atTop atTop) (big : 10 ≤ K) (hk : 1 ≤ k) :
    ∀ᶠ i in atTop, log (((K * size (u i))^2 : ℕ) : ℝ) ^ 2 ≤ k*u i - 1/2 :=
  ((log_late late big).and (late.eventually_ge_atTop 0)).mono fun _ e =>
    e.1.trans (sub_le_sub (le_mul_of_one_le_left e.2 (Nat.one_le_cast.mpr hk)) le_rfl)

theorem shift_late (late : Tendsto u atTop atTop) :
    Tendsto (fun i => u i - 1/2) atTop atTop :=
  by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(1/2)) late

end OrdinaryReduction.Grid
end
end

/- SelectedBounds -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {u : ℕ → ℝ} {ξ : ℕ → ℝ}

variable {R : Digits L 101} (c : Lead R) {s : ℕ} {M : Coefs 101} {f : Y → ℝ}
    {N n : ℕ}

theorem in_unit {a : ℝ} (ha : a ≤ 1/8) :
    inBand Y F T.galois a t ⊆ unitBand Y (t-1/2) :=
  fun _ e =>
    have u := abs_lt.mp e.2
    ⟨by linarith [u.1],by linarith [u.2]⟩

theorem in_mass (hk : 1 ≤ k) (hr : r ≤ 1/(100*k)) (u : ℕ → ℝ) (i : ℕ) :
    (bandMeasure Y (fun j => u j - 1/2) i).real (inBand Y F T.galois r (u i)) =
      (angular T.galois r).real (subgroup F : Set GalQ) :=
  have t := in_unit T (F := F) (t := u i) ((radius_small hk hr).trans (by norm_num))
  by
    rw [bandMeasure,measureReal_restrict_apply (band_open T _ _).measurableSet,
      inter_eq_left.mpr t]
    exact congrArg ENNReal.toReal
      (translate_angular T.galois r (u i) (clopen F).2.measurableSet)

theorem selected_pos (F : Type) [Field F] [NumberField F]
    (hk : 1 ≤ k) (hr : r ≤ 1/(100*k)) (pr : 0 < r) (u : ℕ → ℝ) :
    ∃ δ > 0, ∀ᶠ i in atTop, δ ≤
      (bandMeasure Y (fun j => u j - 1/2) i).real (inBand Y F T.galois r (u i)) :=
  ⟨_,angular_pos T.surjective pr (clopen F).2 ⟨1,(subgroup F).one_mem⟩,
    .of_forall fun _ => (in_mass T hk hr u _).ge⟩

theorem label_deviation (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (hz : z ∈ inBand Y F T.galois r t) {w : PrimePlace L → ℝ}
    (b : BddReal w) :
    (∫ ω, |w ω - 1| ∂selectedMeasure T D h k r t) ≤
      ∫ ω in test T z (subgroup F : Set GalQ), |w ω - 1| ∂channel P z :=
  have m := measurable_child T D h k r t
  have sub := child_sub T (D := D) (h := h) hk hr hz
  have Int : Integrable (fun ω => |w ω - 1|) (channel P z) :=
    (b.integrable.sub (integrable_const _)).abs
  by
    rw [selectedMeasure,← channel_on T m sub]
    exact integral_mono_measure (Measure.restrict_mono_set _ sub)
      (.of_forall fun _ => abs_nonneg _) Int.integrableOn

theorem label_order (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (hz : z ∈ inBand Y F T.galois r t) :
    ∀ᵐ ω ∂selectedMeasure T D h k r t, 0 < markOrder P (charges z) (exp (Y.pos z - 0)) ω :=
  by
    rw [selectedMeasure,← channel_on T (measurable_child T D h k r t) (child_sub T hk hr hz)]
    exact ae_restrict_of_ae (order_ae P z)

end OrdinaryGeometry.Cosets
end
end

/- Matched -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {u : ℕ → ℝ} {ξ : ℕ → ℝ}

variable {R : Digits L 101} (c : Lead R) {s : ℕ} {M : Coefs 101} {f : Y → ℝ}
    {N n : ℕ}

open BesselInequality

variable (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin s) ℤ_[101] (lattice (kernelFunction D h)))
    {C a : ℝ} {E : Set Y}

omit [Sheaves L] [Places L] in
theorem late_error (C : ℝ) :
    ∀ᶠ i in atTop, C * (slack c i 0 + sizeError c i) ≤ 3/8 :=
  have t (a : ℝ) : Tendsto (fun i : ℕ => a / √i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lim : Tendsto (fun i => C * (slack c i 0 + sizeError c i)) atTop (𝓝 0) :=
    by simpa [slack,sizeError] using ((t (c.C + 4)).add (t (2*c.C + 4))).const_mul C
  lim.eventually_le_const (by norm_num)

variable [Averaging L]

theorem matched (hk : 1 ≤ k) (hr : r ≤ 1/(100*k)) (hz : z ∈ inBand Y F T.galois r t)
    (reg : ∀ q ∈ interval r t, RegularAt D h q)
    (ht : 0 ≤ t) (scale : Grid.size t = N) (big : 3 ≤ N)
    (jn : n = ratio g h k * N) (sl : N + (adjusted (system tr hh b)).slack ≤ n)
    (step : Step T.galois (system tr hh b) f) (pc : 0 ≤ C)
    (norm : ∀ y ∈ unitBand Y (k*t-1/2), ‖aggregate T c (system tr hh b) N n f y‖ ≤ C)
    (me : MeasurableSet E)
    (ok : ∀ y ∈ inBand Y F T.galois (1/8) (k*t), y ∉ E →
      GateGood T c (system tr hh b) N n k f y)
    (tiny : C * (slack c N 0 + sizeError c N) ≤ 3/8) (pa : 0 < a) :
    Matched (selectedMeasure T D h k r t)
      (signal T c (system tr hh b) N n z (aggregate T c (system tr hh b) N n f z))
      (fee T k C E z) (tollDist T (k-1) a (aggregate T c (system tr hh b) N n f) z)
      (∫ ω in test T z (subgroup F : Set GalQ),
        |signal T c (system tr hh b) N n z (aggregate T c (system tr hh b) N n f z) ω - 1|
          ∂channel P z) :=
  have p : 0 < N := by omega
  have intR := signal_bound T c p sl z (aggregate T c (system tr hh b) N n f z)
  have intD := tollDist_bdd T (k-1) a (aggregate_bdd T c step p sl)
  have m := measurable_child T D h k r t
  have te := ae_restrict_of_ae (μ := weights P) (s := child T D h k r t)
    ((ae_frob T).and (toll_pos P pa z))
  have good := ((ae_restrict_mem (μ := weights P) m).and te).and
    (label_order T (D := D) (h := h) hk hr hz)
  ⟨intR.integrable,fee_int T me _ _ _,(intD.comp (measurable_const.prodMk measurable_id)).integrable,
    good.mono fun _ e =>
      have hy := translate_band T hk hr hz e.1.1
      have u := exchange T c tr hh b hk hr reg ht scale big jn sl step pc
        (norm _ (in_unit T le_rfl hy)) (ok _ hy) e.1.1 e.1.2.1 e.2 e.1.2.2
      u.trans (add_le_add (by linarith only [tiny]) le_rfl),
    label_deviation T hk hr hz intR,
    fun _ => mul_nonneg (by positivity) (hitBad_nonneg ..),fun _ => rampDist_nonneg ..⟩

end OrdinaryGeometry.Cosets
end
end

/- SequenceFit -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {u : ℕ → ℝ} {ξ : ℕ → ℝ}

variable {R : Digits L 101} (c : Lead R) {s : ℕ} {M : Coefs 101} {f : Y → ℝ}
    {N n : ℕ → ℕ}

open BesselInequality

variable (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin s) ℤ_[101] (lattice (kernelFunction D h)))
    {C : ℝ}

variable [Averaging L]

def ready (T : Tower P Y) (F : Type) [Field F] [NumberField F] (c : Lead R) (M : Coefs 101)
    (N n : ℕ → ℕ) (k : ℕ) (f : Y → ℝ) (u : ℕ → ℝ) (v : ℕ × Y) :=
  v.2 ∈ inBand Y F T.galois (1/8) (k*u v.1) → GateGood T c M (N v.1) (n v.1) k f v.2

theorem sequence_fit (hk : 1 ≤ k) (hr : r ≤ 1/(100*k))
    (step : Step T.galois (system tr hh b) f) (pc : 0 ≤ C) (bound : (∫ y, f y) < C)
    (late : Tendsto u atTop atTop) (grow : Tendsto N atTop atTop) (gn : Tendsto n atTop atTop)
    (scale : ∀ i, Grid.size (u i) = N i) (jn : ∀ i, n i = ratio g h k * N i)
    (le : ∀ i, 10*N i ≤ n i) (A : ℕ) :
    ∀ᶠ i in atTop, ∀ z ∈ inBand Y F T.galois r (u i),
      Matched (selectedMeasure T D h k r (u i))
        (readout T c (system tr hh b) N n f (i,z))
        (fee T k C (exceptions (fun j => k * u j - 1/2)
          (ready T F c (system tr hh b) N n k f u) i) z)
        (tollDist T (k-1) (tollScale (n i) A) (aggregate T c (system tr hh b) (N i) (n i) f) z)
        (deviation T c (system tr hh b) N n f (subgroup F) (i,z)) :=
  have reg := late.eventually (window_regular tr hh r)
  have sup := uniform_aggregate T c step (shift_late (late_multiple hk late)) bound
  have large := (grow.eventually_ge_atTop 3).and (gn.eventually_gt_atTop 0)
  have sl := gn.eventually (adjusted (system tr hh b)).eventually_slack
  have cost := grow.eventually (late_error c C)
  let ρ := fun j => k*u j - 1/2
  let Q := ready T F c (system tr hh b) N n k f u
  (((reg.and sup).and large).and (sl.and (cost.and (late.eventually_ge_atTop 0)))).mono
    fun i e _ hz =>
      have l := e.2.1 (N i) (le i)
      have p : 0 < N i := lt_of_lt_of_le (by decide : 0 < 3) e.1.2.1
      have ok (y) (hy : y ∈ inBand Y F T.galois (1/8) (k*u i))
          (no : y ∉ exceptions ρ Q i) : GateGood T c (system tr hh b) (N i) (n i) k f y :=
        (good_off (in_unit T le_rfl hy) no) hy
      matched T c tr hh b hk hr hz e.1.1.1 e.2.2.2 (scale i) e.1.2.1 (jn i) l step pc
        (fun _ m => e.1.1.2 _ m _ _ p l) (exceptions_meas i) ok e.2.2.1 (tollScale_pos e.1.2.2 A)

end OrdinaryGeometry.Cosets
end
end

/- Gather -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {u : ℕ → ℝ} {ξ : ℕ → ℝ}

variable {R : Digits L 101} (c : Lead R) {s : ℕ} {M : Coefs 101} {f : Y → ℝ}
    {N n : ℕ → ℕ}

open BesselInequality

variable (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin s) ℤ_[101] (lattice (kernelFunction D h)))
    {C : ℝ}



include T tr hh in
theorem have_label (hk : 1 ≤ k) (late : Tendsto u atTop atTop)
    {δ : ℝ} (pδ : 0 < δ)
    (mass : ∀ᶠ i in atTop, δ ≤ Z.primes.mass r (Z.primes.integral h 1) (k*u i)) :
    Nonempty (PrimePlace L) :=
  let ⟨i,e⟩ := (mass.and ((late_multiple hk late).eventually (parent_mass T tr hh r))).exists
  have p := pδ.trans_le (e.1.trans_eq e.2.symm)
  Classical.byContradiction fun no =>
    have he : parent T D h r (k*u i) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun x _ => no ⟨x⟩
    by rw [he,measureReal_empty] at p; exact p.false

variable [Averaging L] [Values T]

theorem gather (hk : 1 ≤ k) (pr : 0 < r) (hr : r ≤ 1/(100*k))
    (hM : RegularSystem (subgroup F) (system tr hh b))
    (o : Optimal T c (system tr hh b) N n (fun i => u i - 1/2) f)
    (par : Optimal T c (system tr hh b) N n (fun i => k*u i - 1/2) f)
    (zero : ∀ z, Y.pos z < 1/2 → f z = 0)
    (late : Tendsto u atTop atTop) (gn : Tendsto n atTop atTop)
    (scale : ∀ i, Grid.size (u i) = N i) (jn : ∀ i, n i = ratio g h k * N i)
    (far : ∀ᶠ i in atTop, log ((n i ^ 2 : ℕ) : ℝ) ^ 2 ≤ u i - 1/2)
    {δ : ℝ} (pδ : 0 < δ)
    (mass : ∀ᶠ i in atTop, δ ≤ Z.primes.mass r (Z.primes.integral h 1) (k*u i)) :
    Nonempty (Probe (PrimePlace L) (fun i => Z.primes.mass r (Z.primes.integral h k)ᶜ (u i))) :=
  let W := system tr hh b
  let C := (W.s : ℝ) + 1
  let ν := fun i => selectedMeasure T D h k r (u i)
  let ξ := fun i => u i - 1/2
  let ρ := fun i => k*u i - 1/2
  let Q := ready T F c W N n k f u
  have ok : ∀ᶠ v in onBands Y ρ, Q v :=
    parent_rigidity T c tr hh b hk hr hM par zero late scale jn pδ mass
  have bound : (∫ y, f y) < C := o.mass.trans_lt (lt_add_one _)
  have pay := fee_limit T (D := D) (h := h) hk hr ok u ξ C
  let ⟨A,tiny⟩ := thin_limit T c (ν := ν) (k-1) o.step o.grow gn o.le o.late far
    (fun _ => selected_le T hk hr)
  let ⟨_,p,pos⟩ := selected_pos T F hk hr pr u
  let ⟨x₀⟩ := have_label T tr hh hk late pδ mass
  Probe.select (ν := ν) x₀ (fun i => Z.primes.mass_nonneg _ _ (u i))
    (selected_identity T tr hh late r k) p pos
    (readout T c W N n f) (fun v => fee T k C (exceptions ρ Q v.1) v.2)
    (fun v => tollDist T (k-1) (tollScale (n v.1) A)
      (aggregate T c W (N v.1) (n v.1) f) v.2)
    (deviation T c W N n f (subgroup F))
    (sequence_fit T c tr hh b hk hr o.step (by unfold C; positivity) bound
      late o.grow gn scale jn o.le A) (o.concentrate hM zero) pay tiny

end OrdinaryGeometry.Cosets
end
end

/- AssembleProbes -/
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Integers MeasureTheory
open Filter Set NumberField OrdinaryGeometry.Fibre MainClauses.AbelianCuspForms
open OrdinaryReduction.PrimeData OrdinaryReduction.Grid OrdinaryGeometry.Translates
open Module Real OrdinaryReduction
open scoped ENNReal Classical Topology
noncomputable section
namespace OrdinaryGeometry.Cosets

variable {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow} (T : Tower P Y)
    {F : Type} [Field F] [NumberField F] {g : ℕ} {B : AbelianVariety F}
    {D : Lattice.Data B g} {Z : Labels F g} {h : ℕ}


variable {r t : ℝ} {k : ℕ}


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {z : Y} {ω : PrimePlace L}

variable {u : ℕ → ℝ} {ξ : ℕ → ℝ}

variable {R : Digits L 101} (c : Lead R) {s : ℕ} {M : Coefs 101} {f : Y → ℝ}
    {N n : ℕ → ℕ}

open BesselInequality

variable (tr : TraceMatch Z D.tate) (hh : h ≤ 2*g)
    (b : Basis (Fin s) ℤ_[101] (lattice (kernelFunction D h)))
    {C : ℝ}

variable [Averaging L] [Values T]

theorem calibrated_probe (hk : 1 ≤ k) (pr : 0 < r) (hr : r ≤ 1/(100*k))
    (hM : RegularSystem (subgroup F) (system tr hh b))
    (zero : ZeroShift T c (system tr hh b)) (late : Tendsto u atTop atTop)
    {δ : ℝ} (pδ : 0 < δ)
    (mass : ∀ᶠ i in atTop, δ ≤ Z.primes.mass r (Z.primes.integral h 1) (k*u i)) :
    Nonempty (Probe (PrimePlace L) (fun i => Z.primes.mass r (Z.primes.integral h k)ᶜ (u i))) :=
  let N := fun i => Grid.size (u i)
  let K := ratio g h k
  have grow : Tendsto N atTop atTop := size_tendsto.comp late
  have big : 10 ≤ K := ratio_large g h k
  have le (i) : 10*N i ≤ K*N i := Nat.mul_le_mul_right _ big
  have t := shift_late late
  have t' := shift_late (late_multiple hk late)
  have far := log_late late big
  have far' := log_late_mul late big hk
  let ⟨_,A,⟨a⟩⟩ := hM.fullFrame (γ := T.galois) T.surjective
  have o := Optimal.frame hM A a (saturation T c zero big grow t far) grow le t
  have par := Optimal.frame hM A a (saturation T c zero big grow t' far') grow le t'
  gather T c tr hh b hk pr hr hM o par (fun _ hz => MainFrame.test_zero T.galois A a hz)
    late (scale_grow grow big) (fun _ => rfl) (fun _ => rfl) far pδ mass

theorem analytic_from_tower
    (weak : ∀ M : Coefs 101, T.MostlyIntegral M → ZeroShift T c M) : AnalyticLaw :=
  fun _ _ _ _ _ _ D y hc _ tr h k _ hg hk r pr hr u late pos =>
    let ⟨_,⟨b⟩⟩ := basis_exists D h
    let ⟨_,pδ,mass⟩ := pos
    have hh := hg.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    have hM := regular_system tr hh b y hc
    have zero := weak _ (mostly_integral tr hh b T)
    ⟨PrimePlace L,inferInstance,calibrated_probe T c tr hh b (by omega) pr hr
      hM zero late pδ mass⟩

end OrdinaryGeometry.Cosets
end
end

/- Exceptional -/
section
open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped MonObj Topology
noncomputable section
namespace OrdinaryGeometry

variable {E : Type} [Field E] [NumberField E]

theorem count_partition (S : Set (FinitePlace E)) (x : ℝ) :
    count Sᶜ x + count S x = count (L := E) Set.univ x :=
  let U (V : Set (FinitePlace E)) := {v | v ∈ V ∧ (absNorm v : ℝ) ≤ x}
  have eqWitness : U Sᶜ ∪ U S = U Set.univ :=
    Set.ext fun v => by
      by_cases t : v ∈ S <;> simp [U,t]
  have dis : Disjoint (U Sᶜ) (U S) := Set.disjoint_left.mpr fun _ m e => m.1 e.1
  (Set.ncard_union_eq dis (bounded_places_finite Sᶜ x) (bounded_places_finite S x)).symm.trans
    (congrArg Set.ncard eqWitness)

theorem NaturalOne.negligible {S : Set (FinitePlace E)} (h : NaturalOne S) :
    Negligible Sᶜ :=
  have h' : Tendsto (fun x : ℝ => (count S x : ℝ) / count (L := E) Set.univ x) atTop (𝓝 1) := h
  have t := primeIdealAsymptotic E
  have lim : Tendsto (fun x : ℝ => (1 - (count S x : ℝ) / count (L := E) Set.univ x) *
      OrdinaryReduction.PrimeData.normalized (count (L := E) Set.univ) x) atTop (𝓝 0) :=
    by simpa only [sub_self,zero_mul] using ((h'.const_sub 1).mul t)
  lim.congr' ((t.eventually_const_lt zero_lt_one).mono fun x e => by
    have nz : (count (L := E) Set.univ x : ℝ) ≠ 0 :=
      fun z => by simp [OrdinaryReduction.PrimeData.normalized,z] at e
    have eqWitness : (count Sᶜ x : ℝ) + count S x = count (L := E) Set.univ x :=
      by exact_mod_cast count_partition S x
    dsimp only [OrdinaryReduction.PrimeData.normalized]
    rw [← mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ nz,← eqWitness,add_sub_cancel_right,
      div_eq_mul_inv _ (x / _),inv_div])

theorem exceptional_of_connected (s : ConnectedDensityOne) : ConnectedOrdinaryReduction :=
  fun K _ _ d hd B _ hb =>
    let ⟨E, fieldE, numE, algE, finE, conn, nat, dir⟩ := s K d hd B hb
    letI : Field E := fieldE
    letI : NumberField E := numE
    letI : Algebra K E := algE
    ⟨E,fieldE,numE,algE,finE,conn,nat.negligible,nat,dir⟩

end OrdinaryGeometry
end
end

/- Logarithmic -/
section
open Filter NumberField ClassFieldTheory
open scoped Topology
noncomputable section
namespace OrdinaryGeometry

variable {E : Type} [Field E] [NumberField E]

theorem total_logarithm (E : Type) [Field E] [NumberField E] :
    Tendsto (fun s => NumberField.Set.primeIdealZetaSum
      (Set.univ : Set (FinitePlace E)) s / logPole s) (𝓝[>] 1) (𝓝 1) :=
  let U : Set (FinitePlace E) := Set.univ
  let ⟨C, hC⟩ := BoundedNearOne.exists_abs_re_le (hasBoundedErrorDensity_true (K := E))
  tendsto_sub_nhds_zero_iff.mp
    (squeeze_zero_norm'
      ((hC.and (tendsto_logPole.eventually_gt_atTop 0)).mono fun s h =>
        have le : |NumberField.Set.primeIdealZetaSum U s - logPole s| ≤ C :=
          by simpa only [primeSum_primeIndicator, one_mul, Complex.sub_re, Complex.ofReal_re]
            using! h.1
        by simpa only [div_sub_one h.2.ne', norm_div, Real.norm_of_nonneg h.2.le,
          Real.norm_eq_abs] using div_le_div_of_nonneg_right le h.2.le)
      (tendsto_logPole.const_div_atTop C))

/-- The relative and logarithmic versions agree for every set of places. -/
theorem logarithm_iff (S : Set (FinitePlace E)) (δ : ℝ) :
    NumberField.Set.HasDirichletDensity S δ ↔
      Tendsto (fun s => NumberField.Set.primeIdealZetaSum S s / Real.log (1 / (s - 1)))
        (𝓝[>] 1) (𝓝 δ) :=
  let U : Set (FinitePlace E) := Set.univ
  have total := total_logarithm E
  have nz : ∀ᶠ s in 𝓝[>] (1:ℝ), NumberField.Set.primeIdealZetaSum U s ≠ 0 :=
    (series_pole E).eventually_ne_atTop 0
  ⟨fun h =>
    have h' : Tendsto (fun s => NumberField.Set.primeIdealZetaSum S s /
        NumberField.Set.primeIdealZetaSum U s) (𝓝[>] 1) (𝓝 δ) := h
    (mul_one δ) ▸ (h'.mul total).congr' (nz.mono fun _ hs =>
      div_mul_div_cancel₀ hs),
   fun h =>
    (div_one δ) ▸ (h.div total one_ne_zero).congr'
      ((tendsto_logPole.eventually_gt_atTop 0).mono fun _ hs =>
        div_div_div_cancel_right₀ hs.ne' _ _)⟩

end OrdinaryGeometry
end
end

/- ComponentImage -/
section
open CategoryTheory NumberField AlgebraicGeometry Set MvPolynomial
noncomputable section
namespace OrdinaryGeometry.Orbit

variable {ι₁ k : Type} [Fintype ι₁] [Field k]

def change (P Q : Matrix ι₁ ι₁ k) : Index ι₁ → MvPolynomial (Index ι₁) k :=
  fun i => ∑ j : ι₁, (∑ l : ι₁, C (P i.2.1 l) * X (i.1,l,j)) * C (Q j i.2.2)

variable [DecidableEq ι₁] {G : Type} [Group G]

theorem change_pt (M N : G →* Matrix ι₁ ι₁ k) (P Q : Matrix ι₁ ι₁ k)
    (h : ∀ σ, N σ = P * M σ * Q) (σ : G) :
    substitution (change P Q) (pt (coords M σ)) = pt (coords N σ) :=
  (substitution_pt _ _).trans (congrArg pt <| funext fun ⟨s,i,j⟩ =>
    by simp [change, coords, h, Matrix.mul_apply])

theorem image_component {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (a : G → X) (b : G → Y) (c : Continuous f) (h : ∀ σ, f (a σ) = b σ) :
    a ⁻¹' connectedComponentIn (closure (range a)) (a 1) ⊆
      b ⁻¹' connectedComponentIn (closure (range b)) (b 1) :=
  have contain : f '' closure (range a) ⊆ closure (range b) :=
    (image_closure_subset_closure_image c).trans (closure_mono <|
      image_subset_iff.mpr (range_subset_iff.mpr fun σ => ⟨σ, (h σ).symm⟩))
  fun σ hs =>
    have w := c.continuousOn.mapsTo_connectedComponentIn
      (subset_closure (mem_range_self (f := a) 1)) (show a σ ∈ _ from hs)
    show b σ ∈ connectedComponentIn (closure (range b)) (b 1) from
      h 1 ▸ h σ ▸ connectedComponentIn_mono _ contain w

end OrdinaryGeometry.Orbit
namespace OrdinaryGeometry.TateCoordinates

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {F : Type} [Field F] {A : Over (Base F)} [GrpObj A] {g : ℕ}

set_option maxHeartbeats 800000 in
theorem kernel_mono_of_change (T U : TateCoordinates A g)
    (P Q : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[101])
    (h : ∀ σ, U.matrix σ = P * T.matrix σ * Q) :
    T.connectedKernel ⊆ U.connectedKernel :=
  let f := (algebraMap ℚ_[101] GeoScalar).comp (algebraMap ℤ_[101] ℚ_[101])
  have hg (σ) : U.geometricMatrix σ =
      f.mapMatrix P * T.geometricMatrix σ * f.mapMatrix Q :=
    (congrArg f.mapMatrix (h σ)).trans
      ((map_mul _ _ _).trans (congrArg (· * f.mapMatrix Q) (map_mul _ _ _)))
  show T.point ⁻¹' connectedComponentIn (closure (range T.point)) (T.point 1) ⊆
      U.point ⁻¹' connectedComponentIn (closure (range U.point)) (U.point 1) from
    Orbit.image_component (Orbit.substitution (Orbit.change (f.mapMatrix P) (f.mapMatrix Q)))
    T.point U.point (Orbit.continuous_substitution _)
    (Orbit.change_pt T.geometricMatrix U.geometricMatrix (f.mapMatrix P) (f.mapMatrix Q) hg)

end OrdinaryGeometry.TateCoordinates
end
end

/- TateSwitch -/
section
open CategoryTheory AlgebraicGeometry Matrix
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.TateCoordinates

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable {F : Type} [Field F] {A : Over (Base F)} [GrpObj A]
  {g : ℕ} (T U : TateCoordinates A g)

def switchLevel (n : ℕ) (x : Coordinates g n) : Coordinates g n :=
  (U.level n).symm (T.level n x)

theorem switch_spec (n : ℕ) (x : Coordinates g n) :
    U.level n (switchLevel T U n x) = T.level n x :=
  (U.level n).apply_symm_apply _

def switchLin (n : ℕ) :
    Coordinates g n →ₗ[ZMod (101^n)] Coordinates g n :=
  AddMonoidHom.toZModLinearMap (101^n)
    (AddMonoidHom.mk' (switchLevel T U n) fun x y =>
      (U.level n).injective (Subtype.ext
        (by rw [switch_spec, U.add, switch_spec, switch_spec, T.add])))

theorem switch_step (n : ℕ) (x : Coordinates g (n+1)) :
    truncate n (switchLevel T U (n+1) x) =
      switchLevel T U n (truncate n x) :=
  (U.level n).injective (Subtype.ext
    (by rw [← U.compat, switch_spec, switch_spec, T.compat]))

theorem lift101 (a : ∀ n : ℕ, ZMod (101^n))
    (ha : ∀ n, ZMod.castHom (pow_dvd_pow 101 (Nat.le_succ n))
      (ZMod (101^n)) (a (n+1)) = a n) :
    ∃ z : ℤ_[101], ∀ n, PadicInt.toZModPow n z = a n :=
  let f (n) := (ZMod.intCast_surjective (a n)).choose
  have hf (n) : (f n : ZMod (101^n)) = a n := (ZMod.intCast_surjective (a n)).choose_spec
  have hd (n : ℕ) : ((101 : ℕ) : ℤ)^n ∣ f (n+1) - f n :=
    let q := ZMod.castHom (pow_dvd_pow 101 (Nat.le_succ n)) (ZMod (101^n))
    have e : (f n : ZMod (101^n)) = (f (n+1) : ZMod (101^n)) :=
      (hf n).trans ((ha n).symm.trans
        ((congrArg q (hf (n+1)).symm).trans (map_intCast q _)))
    by simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 101 hd),
    fun n => (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 101 hd n).trans (hf n)⟩

theorem entry_lift (i j : Fin (2*g)) :
    ∃ z : ℤ_[101], ∀ n, PadicInt.toZModPow n z =
      switchLevel T U n (Pi.single j 1) i :=
  lift101 _ fun n =>
    have e : truncate (g := g) n (Pi.single j 1) = Pi.single j 1 :=
      funext fun k => by
        by_cases h : k = j
        · rw [truncate, h, Pi.single_eq_same, map_one, Pi.single_eq_same]
        · rw [truncate, Pi.single_eq_of_ne h, map_zero, Pi.single_eq_of_ne h]
    congrFun ((switch_step T U n (Pi.single j 1)).trans
      (congrArg (switchLevel T U n) e)) i

def change : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[101] :=
  Matrix.of fun i j => (entry_lift T U i j).choose

theorem change_apply (n : ℕ) (x : Coordinates g n) :
    (PadicInt.toZModPow (p := 101) n).mapMatrix (change T U) *ᵥ x =
      switchLevel T U n x :=
  have e : (PadicInt.toZModPow (p := 101) n).mapMatrix (change T U) =
      LinearMap.toMatrix' (switchLin T U n) :=
    Matrix.ext fun i j => (entry_lift T U i j).choose_spec n
  (congrArg (· *ᵥ x) e).trans (LinearMap.toMatrix'_mulVec (switchLin T U n) x)

theorem red_ext {J : Type} [Fintype J] [DecidableEq J]
    {B C : Matrix J J ℤ_[101]}
    (h : ∀ n, (PadicInt.toZModPow (p := 101) n).mapMatrix B =
      (PadicInt.toZModPow (p := 101) n).mapMatrix C) : B = C :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.mp fun n =>
    congrArg (fun X => X i j) (h n)

end OrdinaryGeometry.TateCoordinates
end
end

/- TateConjugate -/
section
open CategoryTheory AlgebraicGeometry Matrix
open scoped MonObj
noncomputable section
namespace OrdinaryGeometry.TateCoordinates

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
variable {F : Type} [Field F] {A : Over (Base F)} [GrpObj A]
  {g : ℕ} (T U : TateCoordinates A g)

theorem change_inverse : change U T * change T U = 1 :=
  red_ext fun n =>
    Matrix.ext_iff_mulVec.mpr fun x =>
      by rw [map_mul, map_one, ← Matrix.mulVec_mulVec, change_apply, change_apply,
        one_mulVec, switchLevel, switch_spec, Equiv.symm_apply_apply]

theorem change_intertwine (σ : AutOver F) :
    change T U * T.matrix σ = U.matrix σ * change T U :=
  red_ext fun n =>
    Matrix.ext_iff_mulVec.mpr fun x =>
      have key := (T.action σ n x).symm.trans <| (congrArg (fun z => onSource σ ≫ Subtype.val z)
          (switch_spec T U n x).symm).trans (U.action σ n _)
      by
        rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          change_apply, change_apply]
        exact (U.level n).injective (Subtype.ext
          ((congrArg Subtype.val (switch_spec T U n _)).trans key))

theorem changed_action (σ : AutOver F) :
    U.matrix σ = change T U * T.matrix σ * change U T :=
  by rw [change_intertwine, mul_assoc, change_inverse, mul_one]

theorem kernel_independent : T.connectedKernel = U.connectedKernel :=
  Set.Subset.antisymm (kernel_mono_of_change T U _ _ (changed_action T U))
    (kernel_mono_of_change U T _ _ (changed_action U T))

variable {E E' : Type} [Field E] [Algebra F E] [Field E'] [Algebra F E']

theorem range_fixer (j : E →ₐ[F] AlgebraicClosure F) (σ : AutOver F) :
    σ ∈ j.fieldRange.fixingSubgroup ↔ ∀ a : E, σ (j a) = j a :=
  (j.fieldRange.mem_fixingSubgroup_iff σ).trans
    ⟨fun h a => h _ ⟨a,rfl⟩, fun h _ ⟨a,ha⟩ => ha ▸ h a⟩

/-- Agreement inside the same algebraic closure, even with different coordinates. -/
theorem field_independent [NumberField F] (j : E →ₐ[F] AlgebraicClosure F)
    (j' : E' →ₐ[F] AlgebraicClosure F)
    (h : ∀ σ : AutOver F, (∀ a : E, σ (j a) = j a) ↔ σ ∈ T.connectedKernel)
    (h' : ∀ σ : AutOver F, (∀ a : E', σ (j' a) = j' a) ↔ σ ∈ U.connectedKernel) :
    j.fieldRange = j'.fieldRange :=
  have equal : j.fieldRange.fixingSubgroup = j'.fieldRange.fixingSubgroup :=
    Subgroup.ext fun σ => ((range_fixer j σ).trans (h σ)).trans
      ((Set.ext_iff.mp (kernel_independent T U) σ).trans ((range_fixer j' σ).trans (h' σ)).symm)
  (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans
    ((congrArg IntermediateField.fixedField equal).trans
      (InfiniteGalois.fixedField_fixingSubgroup _))

end OrdinaryGeometry.TateCoordinates
end
end

section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions

namespace OrdinaryGeometry.Cosets

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
local instance : Fact (1 < (101 : ℕ)) := ⟨by decide⟩

theorem zero_of_mostly
    {L : Lin} [World L] [Sheaves L] [Places L]
    {P : PrimeDivisors L Nat.Primes} {Y : Flow}
    (T : Tower P Y) [Averaging L] [Values T]
    {R : Digits L 101} (c : Lead R) {M : Coefs 101}
    (h : T.MostlyIntegral M) : ZeroShift T c M :=
  let ⟨out⟩ := weakBound T c h
  out

theorem analyticLaw : AnalyticLaw := by
  obtain ⟨L, _, _, _, _, _, G⟩ := exists_ground
  obtain ⟨Y, U, extend⟩ := G.extension
  obtain ⟨E, _⟩ := extend Y U le_rfl
  let : HasReadings L := G.readings
  obtain ⟨_, ⟨c⟩⟩ := exists_lead L 101
  exact analytic_from_tower (G.tower E) c (fun _ => zero_of_mostly (G.tower E) c)

end OrdinaryGeometry.Cosets
end

section
open MainClauses.AbelianCuspForms

namespace OrdinaryGeometry.Fibre

theorem geometricLaws : GeometricLaws :=
  geometric_direct fromFermatFiles (fun _ _ X => PModel.isCommMonObj X)

end OrdinaryGeometry.Fibre
end

section
namespace OrdinaryGeometry

theorem connectedDensityOne : ConnectedDensityOne :=
  connected_of_laws Fibre.geometricLaws Cosets.analyticLaw

theorem connectedOrdinaryReduction : ConnectedOrdinaryReduction :=
  exceptional_of_connected connectedDensityOne

theorem potentialOrdinaryReduction : PotentialDensityOne :=
  potential_of_connected connectedDensityOne

end OrdinaryGeometry
end
