import Geometry

/-! Theorem A. Every dependency that is not proved locally or in Mathlib
appears explicitly in the theorem types. No spectral assertion is postulated globally. -/
set_option autoImplicit false
noncomputable section
namespace Selberg

/-- One geometric construction shared by both bounds. -/
theorem prime_quotient {Q : Family} (build : Construction Q) (tr : TraceInput Q)
    (vol : VolumeInput Q) (gb : GaussBonnet) {p : ℕ} (hp : p.Prime) :
    ∃ (q r : ℕ) (Γ : Lattice), q.Prime ∧ r.Prime ∧ q ≠ r ∧ Q q r Γ ∧
      ClosedSurface Γ ∧ HasGenus Γ p := by
  obtain ⟨q, r, hq, hr, hne, hc, he⟩ := choose_pair hp
  obtain ⟨Γ, hΓ, hd, hk⟩ := build q r hq hr hne
  have hcl := closed_of_trace tr hq hc hΓ hd hk
  exact ⟨q, r, Γ, hq, hr, hne, hΓ, hcl, genus_of_pair vol gb hp hq hr hne he hΓ hcl⟩

/-- Even at this intermediate step the weak direction uses neither U nor
Atkin-Lehner, and bounds every positive eigenvalue. -/
theorem spectrum_weak {Q : Family} {New : Primitive} (jl : Transfer Q New)
    (s : InputS) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    {Γ : Lattice} (hΓ : Q q r Γ) (cl : ClosedSurface Γ)
    {μ : ℝ} (hμ : μ ∈ PosSpectrum Γ) : 1/4 ≤ μ := by
  obtain ⟨f, hc, hg, _⟩ := jl q r Γ μ hq hr hne hΓ cl hμ
  exact spectral_lower s (Nat.mul_pos hq.pos hr.pos) hc hg

theorem spectrum_strict {Q : Family} {New : Primitive} (jl : Transfer Q New)
    (s : InputS) (u : InputU) (al : AtkinLehner New)
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    {Γ : Lattice} (hΓ : Q q r Γ) (cl : ClosedSurface Γ)
    {μ : ℝ} (hμ : μ ∈ PosSpectrum Γ) : 1/4 < μ := by
  obtain ⟨f, hc, hg, hn⟩ := jl q r Γ μ hq hr hne hΓ cl hμ
  exact spectral_strict s u al (Nat.mul_pos hq.pos hr.pos) (squarefree_level hq hr hne)
    hq (dvd_mul_right q r) hc hg hn

theorem prime_weak {Q : Family} {New : Primitive} (build : Construction Q)
    (tr : TraceInput Q) (vol : VolumeInput Q) (gb : GaussBonnet) (first : FirstExists)
    (jl : Transfer Q New) (s : InputS) {p : ℕ} (hp : p.Prime) :
    HasGap p (fun μ => 1/4 ≤ μ) := by
  obtain ⟨q, r, Γ, hq, hr, hne, hΓ, cl, gen⟩ := prime_quotient build tr vol gb hp
  obtain ⟨μ, hμ⟩ := first Γ cl
  exact ⟨Γ, μ, cl, gen, hμ, spectrum_weak jl s hq hr hne hΓ cl hμ.1⟩

theorem prime_strict {Q : Family} {New : Primitive} (build : Construction Q)
    (tr : TraceInput Q) (vol : VolumeInput Q) (gb : GaussBonnet) (first : FirstExists)
    (jl : Transfer Q New) (s : InputS) (u : InputU) (al : AtkinLehner New)
    {p : ℕ} (hp : p.Prime) : HasGap p (fun μ => 1/4 < μ) := by
  obtain ⟨q, r, Γ, hq, hr, hne, hΓ, cl, gen⟩ := prime_quotient build tr vol gb hp
  obtain ⟨μ, hμ⟩ := first Γ cl
  exact ⟨Γ, μ, cl, gen, hμ, spectrum_strict jl s u al hq hr hne hΓ cl hμ.1⟩

theorem unbounded_of_prime {P : ℝ → Prop} (h : ∀ p : ℕ, p.Prime → HasGap p P)
    (B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧ HasGap p P := by
  obtain ⟨p, hgt, hp⟩ := Nat.exists_infinite_primes (B+1)
  exact ⟨p, hgt, hp, h p hp⟩

/-- Problem 1.3 in the quotient model, conditional on the listed inputs. -/
theorem unbounded_weak {Q : Family} {New : Primitive} (build : Construction Q)
    (tr : TraceInput Q) (vol : VolumeInput Q) (gb : GaussBonnet) (first : FirstExists)
    (jl : Transfer Q New) (s : InputS) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ HasGap p (fun μ => 1/4 ≤ μ) :=
  unbounded_of_prime (fun _ hp => prime_weak build tr vol gb first jl s hp) B

theorem unbounded_strict {Q : Family} {New : Primitive} (build : Construction Q)
    (tr : TraceInput Q) (vol : VolumeInput Q) (gb : GaussBonnet) (first : FirstExists)
    (jl : Transfer Q New) (s : InputS) (u : InputU) (al : AtkinLehner New) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ HasGap p (fun μ => 1/4 < μ) :=
  unbounded_of_prime (fun _ hp => prime_strict build tr vol gb first jl s u al hp) B

end Selberg

