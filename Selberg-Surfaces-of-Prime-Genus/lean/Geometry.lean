import LocalArithmetic
import Maass
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Concrete targets and explicit classical hypotheses for Theorem A. -/
set_option autoImplicit false
noncomputable section
namespace Selberg
open UpperHalfPlane Matrix MeasureTheory
open scoped MatrixGroups

abbrev Lattice := Subgroup SL(2, ℝ)
abbrev OrbitSurface (Γ : Lattice) := Quotient (MulAction.orbitRel Γ ℍ)

/-- A stabilizer may contain the ineffective center. It may not move any point. -/
def NoCone (Γ : Lattice) : Prop :=
  ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → ∀ w : ℍ, g • w = w

/-- The quotient model of a connected closed orientable hyperbolic surface.
Orientation is built into SL₂(R). -/
structure ClosedSurface (Γ : Lattice) : Prop where
  discrete : DiscreteTopology Γ
  proper : ProperlyDiscontinuousSMul Γ ℍ
  compact : CompactSpace (OrbitSurface Γ)
  connected : ConnectedSpace (OrbitSurface Γ)
  smooth : NoCone Γ

/-- For these surfaces the dimension of rational additive characters of Γ
is the first Betti number. The ineffective finite center is invisible over ℚ. -/
def betti (Γ : Lattice) : ℕ := Module.finrank ℚ (Additive Γ →+ ℚ)

def HasGenus (Γ : Lattice) (g : ℕ) : Prop := betti Γ = 2*g

/-- Measurable transversal for the orbits, avoiding multiplicity from ±1. -/
def Area (Γ : Lattice) (a : ℝ) : Prop :=
  ∃ F : Set ℍ, MeasurableSet F ∧ volume F ≠ ⊤ ∧ volume.real F = a ∧
    ∀ z : ℍ, ∃! w : ℍ, w ∈ F ∧ ∃ γ : Γ, γ • z = w

def PosSpectrum (Γ : Lattice) : Set ℝ :=
  {μ | 0 < μ ∧ ∃ f : TestFn, Eigen f μ ∧ ∀ g ∈ Γ, ∀ z : ℍ, f (g • z : ℍ) = f z}

def First (Γ : Lattice) (μ : ℝ) : Prop := IsLeast (PosSpectrum Γ) μ

def HasGap (g : ℕ) (bound : ℝ → Prop) : Prop :=
  ∃ (Γ : Lattice) (μ : ℝ), ClosedSurface Γ ∧ HasGenus Γ g ∧ First Γ μ ∧ bound μ

/-- A common label for the norm-one lattices of maximal orders. The use of
this parameter is coordinated by four independently visible assumptions. -/
abbrev Family := ℕ → ℕ → Lattice → Prop

def Construction (Q : Family) : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r →
    ∃ Γ : Lattice, Q q r Γ ∧ DiscreteTopology Γ ∧ CompactSpace (OrbitSurface Γ)

def TraceInput (Q : Family) : Prop :=
  ∀ (q r : ℕ) [Fact q.Prime] (Γ : Lattice), Q q r Γ →
    ∀ g ∈ Γ, ∃ t : ℤ, (SpecialLinearGroup.mapGL ℝ g).val.trace = t ∧
      Nonempty (LocalUnit q t)

def VolumeInput (Q : Family) : Prop :=
  ∀ (q r : ℕ) (Γ : Lattice), q.Prime → r.Prime → q ≠ r → Q q r Γ →
    Area Γ (Real.pi / 3 * ((q : ℝ) - 1) * ((r : ℝ) - 1))

def GaussBonnet : Prop :=
  ∀ (Γ : Lattice) (a : ℝ), ClosedSurface Γ → Area Γ a →
    a = 2 * Real.pi * ((betti Γ : ℝ) - 2)

def FirstExists : Prop :=
  ∀ Γ : Lattice, ClosedSurface Γ → ∃ μ : ℝ, First Γ μ

/-- Only the newform-existence direction of the spectral correspondence is used. -/
def Transfer (Q : Family) (New : Primitive) : Prop :=
  ∀ (q r : ℕ) (Γ : Lattice) (μ : ℝ), q.Prime → r.Prime → q ≠ r →
    Q q r Γ → ClosedSurface Γ → μ ∈ PosSpectrum Γ →
    ∃ f : TestFn, Cusp (q*r) f μ ∧ Good (q*r) f ∧ New (q*r) f

/-- An upper half-plane fixed point would produce an integral small trace. -/
theorem no_cone_of_trace {Q : Family} (tr : TraceInput Q) {q r : ℕ}
    (hq : q.Prime) (hchoice : q = 13 ∨ q = 37) {Γ : Lattice} (hΓ : Q q r Γ) :
    NoCone Γ := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro g hg z hz
  let A := SpecialLinearGroup.mapGL ℝ g
  change ∀ w : ℍ, A • w = w
  apply forall_smul_eq_self_iff_mem_center.mpr
  change A ∈ Subgroup.center _
  by_contra hnc
  have hd : A.val.det = 1 := by simp [A]
  have he := isElliptic_of_exists_smul_eq_self (g := A) (by rw [hd]; exact zero_lt_one)
    hnc ⟨z, hz⟩
  obtain ⟨t, ht, ⟨w⟩⟩ := tr q r Γ hΓ g hg
  change A.val.discr < 0 at he
  change A.val.trace = (t : ℝ) at ht
  rw [discr_fin_two, hd, ht] at he
  have lo : (-2 : ℝ) < t := by nlinarith [sq_nonneg ((t : ℝ) + 2)]
  have hi : (t : ℝ) < 2 := by nlinarith [sq_nonneg ((t : ℝ) - 2)]
  exact no_small_trace hchoice (by exact_mod_cast lo) (by exact_mod_cast hi) w

theorem closed_of_trace {Q : Family} (tr : TraceInput Q) {q r : ℕ}
    (hq : q.Prime) (hchoice : q = 13 ∨ q = 37) {Γ : Lattice} (hΓ : Q q r Γ)
    (hd : DiscreteTopology Γ) (hc : CompactSpace (OrbitSurface Γ)) : ClosedSurface Γ :=
  ⟨hd, by infer_instance, hc, by infer_instance, no_cone_of_trace tr hq hchoice hΓ⟩

theorem genus_of_pair {Q : Family} (vol : VolumeInput Q) (gb : GaussBonnet)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (hpair : (q-1)*(r-1) = 12*(p-1)) {Γ : Lattice}
    (hΓ : Q q r Γ) (closed : ClosedSurface Γ) : HasGenus Γ p := by
  have a := gb Γ _ closed (vol q r Γ hq hr hne hΓ)
  have h : ((q : ℝ)-1)*((r : ℝ)-1) = 12*((p : ℝ)-1) := by
    have t := congrArg (fun n : ℕ => (n : ℝ)) hpair
    simpa only [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_sub hr.one_le,
      Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_ofNat] using t
  have he : Real.pi * (betti Γ : ℝ) = Real.pi * (2 * (p : ℝ)) := by
    linear_combination -a/2 + Real.pi/6 * h
  have e := mul_left_cancel₀ Real.pi_pos.ne' he
  unfold HasGenus
  exact_mod_cast e

end Selberg

