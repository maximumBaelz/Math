import ESExteriorNewtonA
import ESExteriorCountD
import ESNewton

/-!
# Graded traces and elementary symmetric sums

The trace recursion is transported along a ring homomorphism. The assumed
power sums are used only in exponent one on each degree and in arbitrary
positive exponent in degree one.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Polynomial

namespace NumberFieldES.Taylor.ExteriorOps
variable {K : Type} [Field K] {n : ℕ} {H : ℕ → Type}
  [∀ r, AddCommGroup (H r)] [∀ r, Module K (H r)] [∀ r, FiniteDimensional K (H r)]
  {F : ∀ r, Module.End K (H r)}

theorem trace_polynomials (A : ExteriorOps K n H F) (ι : K →+* ℂ) (P : ℕ → ℤ[X])
    (hp : ∀ i m : ℕ, (((P i).aroots ℂ).map (· ^ m)).sum =
      ι (LinearMap.trace K (H i) ((F i)^m))) :
    ∀ i, ((P i).aroots ℂ).sum = ((P 1).aroots ℂ).esymm i := by
  obtain ⟨T,h0,hr,ht⟩ := A.newton
  let t : ℕ → ℂ := fun r => ι (LinearMap.trace K (H r) (F r))
  let U : ℕ → ℕ → ℂ := fun r i => ι (T r i)
  have hz : t 0 = 1 := by
    dsimp only [t]
    rw [A.tr_zero, map_one]
  have uz (i : ℕ) : U 0 i = 0 := by
    dsimp only [U]
    rw [h0, map_zero]
  have ur (r : ℕ) : U r 0 = (r : ℂ) * t r := by
    dsimp only [U, t]
    rw [hr, map_mul, map_natCast]
  have us (r i : ℕ) : U (r+1) i =
      (((P 1).aroots ℂ).map (fun z => z^(i+1))).sum * t r - U r (i+1) := by
    dsimp only [U, t]
    rw [ht, map_sub, map_mul, hp 1 (i+1)]
  have he := ESNewton.trace_esymm ((P 1).aroots ℂ) t hz U uz ur us
  intro i
  have hi : ((P i).aroots ℂ).sum = t i := by simpa [t] using hp i 1
  exact hi.trans (he i)

theorem exterior_traces (A : ExteriorOps K n H F) (ι : K →+* ℂ) (P : ℕ → ℤ[X])
    (hp : ∀ i m : ℕ, (((P i).aroots ℂ).map (· ^ m)).sum =
      ι (LinearMap.trace K (H i) ((F i)^m))) (g : ℕ) :
    ExteriorTraces g P := by
  intro i _
  exact A.trace_polynomials ι P hp i

end NumberFieldES.Taylor.ExteriorOps

#print axioms NumberFieldES.Taylor.ExteriorOps.exterior_traces
