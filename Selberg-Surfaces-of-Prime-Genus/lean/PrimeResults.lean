import HilbertConstruction
import TrivialLevel
import SystolePaper

/-!
# Prime genera

Each of the four classical inputs below is stated independently of the
Maass result. Arithmetic orders, smoothness, compactness and the Hecke
calculations are proved internally. The inequalities quantify over the
positive spectrum on the actual quotient.
-/
set_option autoImplicit false
noncomputable section
namespace Selberg
open NewTrace

theorem prime_geometric (vol : CovolumeFormula) (gb : GaussBonnet)
    {p : ℕ} (hp : p.Prime) :
    ∃ Γ : Lattice, ClosedSurface Γ ∧ HasGenus Γ p := by
  have cov := factor_volume vol
  obtain ⟨_,_,Γ,_,_,_,_,cl,gen⟩ :=
    prime_quotient (order_construction constructed_orders cov) order_trace cov gb hp
  exact ⟨Γ,cl,gen⟩

variable (vol : CovolumeFormula) (gb : GaussBonnet)
    (sp : CompactSpectrum) (jl : Correspondence)
include vol gb sp jl

/-- S alone, and only at infinitely many levels with trivial character. -/
theorem original_question
    (hs : {p : ℕ | p.Prime ∧
      Interface.EigenformsClause (1 : DirichletCharacter ℂ (13*p))}.Infinite)
    (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ HasGap p (fun μ => 1/4 ≤ μ) :=
  unbounded_trivial constructed_orders vol gb sp jl hs B

theorem theorem_A_weak (s : Interface.FirstClause) {p : ℕ} (hp : p.Prime) :
    HasGap p (fun μ => 1/4 ≤ μ) :=
  from_spectrum constructed_orders vol gb sp (fun hΓ hμ =>
    all_positive_trivial (s _ (Nat.mul_pos hΓ.1.pos hΓ.2.1.pos) 1) jl hΓ hμ) hp

theorem theorem_A (gln : Interface.Forms) {p : ℕ} (hp : p.Prime) :
    ∃ (Γ : Lattice) (μ : ℝ), ClosedSurface Γ ∧ HasGenus Γ p ∧
      IsLeast (PosSpectrum Γ) μ ∧ 1/4 < μ :=
  from_spectrum (P := fun μ => 1/4 < μ) constructed_orders vol gb sp
    (fun hΓ hμ =>
      let h := gln _ (Nat.mul_pos hΓ.1.pos hΓ.2.1.pos) 1
      strict_trivial h.1 h.2 jl hΓ hμ) hp

theorem A_sequence (gln : Interface.Forms) :
    Nonempty (DiscriminantSequence (fun μ => 1/4 < μ)) :=
  growing_product_reduced constructed_orders vol gb sp jl all_fibres gln

theorem A_sequence_weak (s : Interface.FirstClause) :
    Nonempty (DiscriminantSequence (fun μ => 1/4 ≤ μ)) :=
  growing_product_weak constructed_orders vol gb sp jl all_fibres (Interface.specOfFirst s)

theorem A_unbounded (gln : Interface.Forms) (B : ℕ) (R : ℝ) :
    ∃ (p : ℕ) (Γ : Lattice) (μ : ℝ), B < p ∧ p.Prime ∧ ClosedSurface Γ ∧
      HasGenus Γ p ∧ First Γ μ ∧ 1/4 < μ ∧ R < systole Γ := by
  obtain ⟨p,Γ,μ,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    large_reduced constructed_orders vol gb sp jl all_fibres gln B R
  exact ⟨p,Γ,μ,h₁,h₂,h₃,h₄,h₅,h₆,(longMoves_iff_systole h₃ R).mp h₇⟩

end Selberg

