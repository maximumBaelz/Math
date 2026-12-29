import AOrderIntegral

/-! Existence of a maximal quaternion order by the trace-dual bound. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
variable {a b : ℚ}

/-- The dual of the displayed basis for the pairing (x,y) ↦ 2·re(xy).
    Each diagonal entry of the coordinate matrix is inverted separately. -/
def traceLattice (a b : ℚ) : Submodule ℤ (Rational a b) :=
  coordinateLattice a b (2 : ℚ)⁻¹ (2 * a * a.den)⁻¹ (2 * b * b.den)⁻¹
    (-(2 * a * b * a.den * b.den))⁻¹

/-- All integral overorders of the basic order lie in a *single* finite
    ℤ-module. This uses integrality of the traces of four products. -/
theorem trace_bound (ha : a ≠ 0) (hb : b ≠ 0) {P : Subalgebra ℤ (Rational a b)}
    (hP : Module.Finite ℤ P) (h : basicOrder a b ≤ P) :
    P.toSubmodule ≤ traceLattice a b := by
  intro x hx
  obtain ⟨m₀, hm₀⟩ := trace_integral hP (show x ∈ P from hx)
  obtain ⟨m₁, hm₁⟩ := trace_integral hP (P.mul_mem hx (h (stepI_mem a b)))
  obtain ⟨m₂, hm₂⟩ := trace_integral hP (P.mul_mem hx (h (stepJ_mem a b)))
  obtain ⟨m₃, hm₃⟩ := trace_integral hP (P.mul_mem hx (h (stepK_mem a b)))
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have he : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  refine ⟨(m₀, m₁, m₂, m₃), ?_⟩
  ext <;> simp [coordinateMap, hm₀, hm₁, hm₂, hm₃, stepI, stepJ, stepK] <;>
    field_simp

/-- Existence of a maximal order for every nondegenerate rational Hilbert
    symbol. Maximality is among *all* orders, since any further overorder
    still contains the chosen basic order. -/
theorem exists_maximal_order (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ O : Subalgebra ℤ (Rational a b), IsMaximalOrder O := by
  let D := traceLattice a b
  let : Module.Finite ℤ D := coordinateLattice_finite _ _ _ _ _ _
  let lift (P : Subalgebra ℤ (Rational a b)) := P.toSubmodule.comap D.subtype
  let S : Set (Submodule ℤ D) :=
    {p | ∃ P : Subalgebra ℤ (Rational a b), IsOrder P ∧ basicOrder a b ≤ P ∧ lift P = p}
  have hS : S.Nonempty :=
    ⟨lift (basicOrder a b), basicOrder a b, basic_isOrder a b, le_rfl, rfl⟩
  obtain ⟨p, ⟨O, hO, hB, rfl⟩, hmax⟩ := wellFounded_gt.has_min S hS
  refine ⟨O, hO, ?_⟩
  intro P hP hle
  have hBP := hB.trans hle
  have hDP : P.toSubmodule ≤ D := trace_bound ha hb hP.1 hBP
  have hOP : lift O ≤ lift P := Submodule.comap_mono (show O.toSubmodule ≤ P.toSubmodule from hle)
  have hPO : lift P ≤ lift O := by
    by_contra hn
    exact hmax (lift P) ⟨P, hP, hBP, rfl⟩ (lt_of_le_not_ge hOP hn)
  apply le_antisymm _ hle
  intro x hx
  let y : D := ⟨x, hDP hx⟩
  exact show y ∈ lift O from hPO (show y ∈ lift P from hx)

end Selberg.QuaternionOrder
