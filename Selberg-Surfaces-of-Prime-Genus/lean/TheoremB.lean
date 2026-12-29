import Sharp
import Hecke
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open Asymptotics

/-- L(2,χ₋₃), grouped into successive residue classes modulo three. -/
def block (n : ℕ) : ℝ := 1/(3*n+1:ℝ)^2 - 1/(3*n+2:ℝ)^2
def L₃ := ∑' n : ℕ, block n

theorem L₃_series : Summable block ∧ 0 < L₃ := by
  have hp (n : ℕ) : 0 ≤ block n := by
    unfold block
    apply sub_nonneg.mpr
    gcongr
    norm_num
  let w (n : ℕ) := 2/((n:ℝ)+1)
  have h (n : ℕ) : block n ≤ w n - w (n+1) := by
    unfold block w
    apply (sub_le_self _ (by positivity)).trans
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := (telescope hp (w := w) (by intro n; unfold w; positivity) h).1
  exact ⟨hs, lt_of_lt_of_le (by norm_num [block] : 0 < block 0)
    (hs.le_tsum 0 fun n _ => hp n)⟩

variable {X : Type*} [TopologicalSpace X] [Nonempty X]

theorem fill_cusps {N : ℕ} {F : X → ℝ} {lam gap : ℝ} (hn : 7 ≤ N)
    (g : Level N L₃ F) (v : Rayleigh F lam gap) :
    metric F * gap ≤ lam ∧
    factor N L₃ ≤ metric F ∧
    1+45*L₃/(N:ℝ)^2 < factor N L₃ ∧
    (InputS → Transfer N gap → 1/4 + 45*L₃/(4*(N:ℝ)^2) < lam) := by
  obtain ⟨h1,h2,h3,h4⟩ := theoremB g hn L₃_series.2 v
  exact ⟨h1,h2,h3,fun s tr => h4 (gap_lower hn s tr)⟩

theorem filling_asymptotic {f : ℕ → X → ℝ}
    (levels : ∀ n : ℕ, 7 ≤ n → Nonempty (Level n L₃ (f n))) :
    (fun n : ℕ => metric (f n) - (1+45*L₃/(n:ℝ)^2)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)⁻¹)^4) :=
  sharp L₃_series.2 levels

end Fill

