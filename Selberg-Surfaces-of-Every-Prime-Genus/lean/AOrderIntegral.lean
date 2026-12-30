import AOrderTrace
import Mathlib.RingTheory.Noetherian.Basic

set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
variable {a b : ℚ}

/-- An integral lattice with prescribed rational step in each quaternion coordinate. -/
def coordinateMap (a b r s t u : ℚ) :
    (ℤ × ℤ × ℤ × ℤ) →ₗ[ℤ] Rational a b where
  toFun x := ⟨x.1 * r, x.2.1 * s, x.2.2.1 * t, x.2.2.2 * u⟩
  map_add' x y := by ext <;> simp [add_mul]
  map_smul' n x := by ext <;> simp [zsmul_eq_mul, mul_assoc]

def coordinateLattice (a b r s t u : ℚ) : Submodule ℤ (Rational a b) :=
  LinearMap.range (coordinateMap a b r s t u)

theorem coordinateLattice_finite (a b r s t u : ℚ) :
    Module.Finite ℤ (coordinateLattice a b r s t u) := by
  apply Module.Finite.of_surjective (coordinateMap a b r s t u).rangeRestrict
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- Let d and e be the denominators of a and b. The integral basis candidates
    1, di, ej, de·ij obey the multiplication law with parameters a·d² and b·e². -/
def basicLattice (a b : ℚ) : Submodule ℤ (Rational a b) :=
  coordinateLattice a b 1 a.den b.den (a.den * (b.den : ℚ))

theorem basic_one (a b : ℚ) : (1 : Rational a b) ∈ basicLattice a b := by
  refine ⟨(1, 0, 0, 0), ?_⟩
  ext <;> simp [coordinateMap]

theorem basic_mul (x y : Rational a b)
    (hx : x ∈ basicLattice a b) (hy : y ∈ basicLattice a b) :
    x * y ∈ basicLattice a b := by
  obtain ⟨⟨x₀, x₁, x₂, x₃⟩, rfl⟩ := hx
  obtain ⟨⟨y₀, y₁, y₂, y₃⟩, rfl⟩ := hy
  let A : ℤ := a.num * a.den
  let B : ℤ := b.num * b.den
  refine ⟨(x₀*y₀ + A*x₁*y₁ + B*x₂*y₂ - A*B*x₃*y₃,
           x₀*y₁ + x₁*y₀ - B*x₂*y₃ + B*x₃*y₂,
           x₀*y₂ + A*x₁*y₃ + x₂*y₀ - A*x₃*y₁,
           x₀*y₃ + x₁*y₂ - x₂*y₁ + x₃*y₀), ?_⟩
  ext <;> simp [coordinateMap, A, B, ← Rat.mul_den_eq_num] <;> ring

/-- A concrete order available for every rational Hilbert symbol. -/
def basicOrder (a b : ℚ) : Subalgebra ℤ (Rational a b) :=
  (basicLattice a b).toSubalgebra (basic_one a b) basic_mul

def stepI (a b : ℚ) : Rational a b := ⟨0, a.den, 0, 0⟩
def stepJ (a b : ℚ) : Rational a b := ⟨0, 0, b.den, 0⟩
def stepK (a b : ℚ) : Rational a b := ⟨0, 0, 0, a.den * (b.den : ℚ)⟩

theorem stepI_mem (a b : ℚ) : stepI a b ∈ basicOrder a b := by
  refine ⟨(0, 1, 0, 0), ?_⟩
  ext <;> simp [coordinateMap, stepI]

theorem stepJ_mem (a b : ℚ) : stepJ a b ∈ basicOrder a b := by
  refine ⟨(0, 0, 1, 0), ?_⟩
  ext <;> simp [coordinateMap, stepJ]

theorem stepK_mem (a b : ℚ) : stepK a b ∈ basicOrder a b := by
  refine ⟨(0, 0, 0, 1), ?_⟩
  ext <;> simp [coordinateMap, stepK]

theorem basic_isOrder (a b : ℚ) : IsOrder (basicOrder a b) := by
  refine ⟨coordinateLattice_finite a b 1 a.den b.den (a.den * (b.den : ℚ)), ?_⟩
  rw [Submodule.eq_top_iff']
  intro x
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have he : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  have hx : x = x.re • (1 : Rational a b) + (x.imI / a.den) • stepI a b +
      (x.imJ / b.den) • stepJ a b + (x.imK / (a.den * (b.den : ℚ))) • stepK a b := by
    ext <;> simp [stepI, stepJ, stepK, hd, he, mul_ne_zero hd he]
  let M := Submodule.span ℚ (basicOrder a b : Set (Rational a b))
  rw [hx]
  exact M.add_mem (M.add_mem (M.add_mem
    (M.smul_mem _ (Submodule.subset_span (basicOrder a b).one_mem))
    (M.smul_mem _ (Submodule.subset_span (stepI_mem a b))))
    (M.smul_mem _ (Submodule.subset_span (stepJ_mem a b))))
    (M.smul_mem _ (Submodule.subset_span (stepK_mem a b)))

end Selberg.QuaternionOrder
