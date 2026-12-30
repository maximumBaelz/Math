import TraceEndpoint
import Weyl
import Mathlib.Data.Nat.PrimeFin
set_option autoImplicit false
noncomputable section
namespace Selberg
open NewTrace

/-- Maximal-order covolume formula, in its discriminant formulation. -/
def CovolumeFormula : Prop :=
  ∀ q r Γ, orderFamily q r Γ →
    Area Γ (Real.pi / 3 * ∏ p ∈ (q*r).primeFactors, ((p:ℝ)-1))

theorem factor_volume (vol : CovolumeFormula) : VolumeInput orderFamily := by
  intro q r Γ hq hr hne hΓ
  have h := vol q r Γ hΓ
  rw [Nat.primeFactors_mul hq.ne_zero hr.ne_zero,hq.primeFactors,hr.primeFactors,
    Finset.singleton_union,Finset.prod_insert (by simpa using hne),Finset.prod_singleton,
    ← mul_assoc] at h
  exact h

/-- The gln bound at good primes is sufficient for the weak theorem. -/
theorem all_positive {q r : ℕ} {Γ : Lattice} {μ : ℝ}
    (s : Fill.InputS) (jl : Correspondence) (fd : Fibres)
    (hΓ : orderFamily q r Γ) (hm : μ ∈ PosSpectrum Γ) : 1/4 ≤ μ := by
  rw [jl q r Γ hΓ] at hm
  have hp := Nat.mul_pos hΓ.1.pos hΓ.2.1.pos
  obtain ⟨_,v,hv,_⟩ := hm
  exact weak hp s hv (fd _ hp μ)

theorem from_spectrum (ex : OrderExistence orderFamily)
    (vol : CovolumeFormula) (gb : GaussBonnet) (sp : CompactSpectrum)
    {P : ℝ → Prop} (h : ∀ {q r Γ μ}, orderFamily q r Γ → μ ∈ PosSpectrum Γ → P μ)
    {p : ℕ} (hp : p.Prime) : HasGap p P := by
  have cov := factor_volume vol
  obtain ⟨q,r,Γ,_,_,_,hΓ,cl,gen⟩ := prime_quotient (order_construction ex cov)
    order_trace cov gb hp
  obtain ⟨μ,hμ⟩ := first_of_discrete sp Γ cl
  exact ⟨Γ,μ,cl,gen,hμ,h hΓ hμ.1⟩

variable (ex : OrderExistence orderFamily) (vol : CovolumeFormula)
    (gb : GaussBonnet) (sp : CompactSpectrum) (jl : Correspondence)
    (fd : Fibres)
include ex vol gb sp jl fd

theorem prime_reduced_weak (s : Fill.InputS) {p : ℕ} (hp : p.Prime) :
    HasGap p (fun μ => 1/4 ≤ μ) :=
  from_spectrum ex vol gb sp (fun hΓ hμ => all_positive s jl fd hΓ hμ) hp

theorem prime_reduced (gln : Interface.Forms) {p : ℕ} (hp : p.Prime) :
    HasGap p (fun μ => 1/4 < μ) :=
  from_spectrum ex vol gb sp (fun hΓ hμ => gap_strict gln jl fd hΓ hμ) hp

theorem large_reduced (gln : Interface.Forms) (B : ℕ) (R : ℝ) :
    ∃ (p : ℕ) (Γ : Lattice) (μ : ℝ), B < p ∧ p.Prime ∧ ClosedSurface Γ ∧
      HasGenus Γ p ∧ First Γ μ ∧ 1/4 < μ ∧ LongMoves Γ R := by
  have cov := factor_volume vol
  obtain ⟨p, Γ, hB, hp, _, hΓ, cl, gen, hm⟩ :=
    large_quotient (order_construction ex cov) order_trace cov gb order_faithful B R
  obtain ⟨μ,hμ⟩ := first_of_discrete sp Γ cl
  exact ⟨p, Γ, μ, hB, hp, cl, gen, hμ, gap_strict gln jl fd hΓ hμ.1, hm⟩

end Selberg

