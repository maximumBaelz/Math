import AOrderDiscrete
import Mathlib.RingTheory.Finiteness.Cardinality

/-! An elementary finite colouring of norm-one group elements.
If two elements have the same colour, their ratio has trace 2 modulo 5.
This also works at discriminants whose orbifolds have cone points. -/

set_option autoImplicit false
noncomputable section
namespace Selberg
open QuaternionOrder Matrix
open scoped MatrixGroups

namespace QuaternionOrder

variable {a b : ℚ} {O : Subalgebra ℤ (Rational a b)}

/-- Reducing a choice of coordinates in a finite set of ℤ-generators
gives enough colours, even if that set is not a basis. -/
theorem residue_colours (hO : Module.Finite ℤ O) :
    ∃ n : ℕ, ∃ c : O → (Fin n → ZMod 5), ∀ u v : O, c u = c v →
      ∃ w : O, (v : Rational a b) - u = (5 : ℤ) • (w : Rational a b) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ O
  choose r hr using hf
  refine ⟨n, fun x i => (r x i : ZMod 5), ?_⟩
  intro u v hc
  have hm : ∀ i : Fin n, ∃ w : ℤ, r v i - r u i = 5 * w := by
    intro i
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 5).mp (congrFun hc i)
  choose w hw using hm
  have he : r v - r u = (5 : ℤ) • w := by
    funext i
    exact hw i
  have h : v - u = (5 : ℤ) • f w := by
    simpa only [map_sub, hr, map_smul] using congrArg f he
  exact ⟨f w, by simpa only [map_sub, map_smul] using! congrArg O.val h⟩

/-- If u and v agree mod 5, then (trd(u⁻¹ v) − 2)/5 is a rational
scalar belonging to the order.  Thus it is an integer. -/
theorem trace_congruence (hO : Module.Finite ℤ O) {u v w : Rational a b}
    (hu : star u * u = 1) (hv : star v * v = 1)
    (hsu : star u ∈ O) (hsv : star v ∈ O) (hw : w ∈ O)
    (e : v - u = (5 : ℤ) • w) :
    ∃ t : ℤ, 2 * (star u * v).re = 2 + 5 * (t : ℚ) := by
  let d := (star u - star v) * w
  let c := 2 * (star u * v).re - 2
  have hd : (5 : ℤ) • d = algebraMap ℚ (Rational a b) c := by
    dsimp only [d, c]
    rw [← mul_smul_comm, ← e, map_sub, ← add_conjugate, star_mul, star_star,
      sub_mul, mul_sub, mul_sub, hu, hv, map_ofNat, ← one_add_one_eq_two]
    abel
  have hs : algebraMap ℚ (Rational a b) (c / 5) = d := by
    have e' : (5 : ℚ) • algebraMap ℚ (Rational a b) (c / 5) = (5 : ℚ) • d := by
      rw [Algebra.smul_def, ← map_mul, show (5 : ℚ)*(c/5) = c by ring, ← hd]
      norm_num [Algebra.smul_def, zsmul_eq_mul]
    exact (smul_right_injective (R := ℚ) (M := Rational a b) (by norm_num : (5 : ℚ) ≠ 0)) e'
  obtain ⟨t, ht⟩ := integral_scalar hO (c/5) (by rw [hs]; exact O.mul_mem (O.sub_mem hsu hsv) hw)
  exact ⟨t, by rw [ht]; dsimp [c]; ring⟩

theorem ratio_norm {u v : Rational a b} (hu : star u * u = 1) (hv : star v * v = 1) :
    star (star u * v) * (star u * v) = 1 := by
  rw [star_mul, star_star, ← mul_assoc, mul_assoc (star v) u (star u), ← star_comm_self',
    hu, mul_one, hv]

end QuaternionOrder

variable {Q : Family} {q r : ℕ} {Γ : Lattice}

/-- Countability and a finite partition with a trace gap for differences
of two group elements in the same class. -/
theorem OrderModels.colours (h : OrderModels Q) (hΓ : Q q r Γ) :
    Countable Γ ∧ ∃ n : ℕ, ∃ c : Γ → (Fin n → ZMod 5), ∀ g k : Γ, c g = c k →
      ∃ t : ℤ, (g.val⁻¹ * k.val).val.trace = 2 + 5 * (t : ℝ) := by
  obtain ⟨_, _, _, a, b, _, _, _, O, hO, σ, e⟩ := h q r Γ hΓ
  have lift : ∀ g : Γ, ∃ x : O, star x.val ∈ O ∧ star x.val * x.val = 1 ∧
      realRep σ x.val = g.val.val := by
    intro g
    obtain ⟨x, hx, hu, ex⟩ := (e g.val).mp g.property
    obtain ⟨y, hy, _, ey⟩ := (e g.val⁻¹).mp (Γ.inv_mem g.property)
    have e' := realRep_injective σ ((realRep_conjugate σ x hu g.val ex).trans ey.symm)
    exact ⟨⟨x, hx⟩, e'.symm ▸ hy, hu, ex⟩
  choose x hxs hx ex using lift
  constructor
  · have : Module.Finite ℤ O := hO.1.1
    have inj : Function.Injective x := by
      intro g k h
      apply Subtype.ext
      apply Subtype.ext
      rw [← ex, ← ex, h]
    obtain ⟨_, _, sur⟩ := Module.Finite.exists_fin' ℤ O
    have : Countable O := sur.countable
    exact inj.countable
  obtain ⟨n, c, hc⟩ := residue_colours hO.1.1
  refine ⟨n, c ∘ x, ?_⟩
  intro g k hck
  obtain ⟨w, hw⟩ := hc (x g) (x k) hck
  obtain ⟨t, ht⟩ := trace_congruence hO.1.1 (hx g) (hx k) (hxs g) (hxs k) w.property hw
  have eg : realRep σ (star (x g).val * (x k).val) = (g.val⁻¹ * k.val).val := by
    rw [map_mul, realRep_conjugate σ _ (hx g) _ (ex g), ex, SpecialLinearGroup.coe_mul]
  refine ⟨t, ?_⟩
  change (SpecialLinearGroup.mapGL ℝ (g.val⁻¹ * k.val)).val.trace = _
  rw [real_trace σ _ (ratio_norm (hx g) (hx k)) _ eg, ht]
  norm_num

end Selberg

