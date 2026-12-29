import OrthogonalTraceCusp

/-! The two trace-kernel conditions agree with Petersson orthogonality
against the lower-level cusp eigenspace before and after partial Fricke. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.NewTrace

open UpperHalfPlane
variable {q r : ℕ} {μ : ℝ} {f : TestFn}

/-- Use the first degeneracy map twice, applying Fricke to the upper-level
form for the second test. Both pairings are on the common Γ(qr) cover. -/
def OrthogonalAt (q r : ℕ) (f : TestFn) (μ : ℝ) : Prop :=
  CuspOrthogonal q r μ (fun z : ℍ => f z) ∧
    ∃ (a b : ℤ) (h : (q:ℤ)*a - (r:ℤ)*b = 1) (hq : 0 < q),
      CuspOrthogonal q r μ (fun z => f (Fricke.w q r a b h hq z))

theorem newAt_iff_orthogonal (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (hf : Cusp (q*r) f μ) : NewAt q r f ↔ OrthogonalAt q r f μ := by
  have hN : 2 < q*r := by nlinarith [hq.two_le,hr.two_le]
  have hqr := hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hr).mpr hne)
  have eq {u : TestFn} (hu : Cusp (q*r) u μ)
      {a b : ℤ} (h : (q:ℤ)*a - (r:ℤ)*b = 1) :
      Kernel q r (fun z => u z) ↔ CuspOrthogonal q r μ (fun z : ℍ => u z) :=
    ⟨cusp_orthogonal_of_kernel hN (representatives hq h) hu,
      kernel_of_cusp_orthogonal hq hqr hN hu⟩
  have ew {a b : ℤ} (h : (q:ℤ)*a - (r:ℤ)*b = 1) (hp : 0 < q) :
      Kernel q r (fun z => f (Fricke.w q r a b h hp z)) ↔
        CuspOrthogonal q r μ (fun z => f (Fricke.w q r a b h hp z)) := by
    let u : TestFn := fun z => f (Fricke.w q r a b h hp (ofComplex z))
    have hu (z : ℍ) : u z = f (Fricke.w q r a b h hp z) := by simp [u]
    simpa only [hu] using eq (Fricke.cusp h hp hf hu) h
  constructor
  · rintro ⟨hk,a,b,h,hp,hw⟩
    exact ⟨(eq hf h).mp hk,a,b,h,hp,(ew h hp).mp hw⟩
  · rintro ⟨ho,a,b,h,hp,hw⟩
    exact ⟨(eq hf h).mpr ho,a,b,h,hp,(ew h hp).mpr hw⟩

def OrthogonalSpectrum (q r : ℕ) : Set ℝ :=
  {μ | 0 < μ ∧ ∃ f, Cusp (q*r) f μ ∧ OrthogonalAt q r f μ ∧ OrthogonalAt r q f μ}

theorem spectrum_eq_orthogonal (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    NewSpectrum q r = OrthogonalSpectrum q r := by
  ext μ
  constructor
  · rintro ⟨hμ,f,hf,hq',hr'⟩
    exact ⟨hμ,f,hf,(newAt_iff_orthogonal hq hr hne hf).mp hq',
      (newAt_iff_orthogonal hr hq hne.symm (by rwa [mul_comm])).mp hr'⟩
  · rintro ⟨hμ,f,hf,hq',hr'⟩
    exact ⟨hμ,f,hf,(newAt_iff_orthogonal hq hr hne hf).mpr hq',
      (newAt_iff_orthogonal hr hq hne.symm (by rwa [mul_comm])).mpr hr'⟩

/-- This recasts the spectral correspondence, keeping the transfer itself explicit. -/
theorem correspondence_iff_orthogonal :
    Correspondence ↔ ∀ q r Γ, orderFamily q r Γ →
      PosSpectrum Γ = OrthogonalSpectrum q r := by
  have e {q r Γ} (hΓ : orderFamily q r Γ) :=
    spectrum_eq_orthogonal hΓ.1 hΓ.2.1 hΓ.2.2.1
  exact ⟨fun h q r Γ hΓ => (h q r Γ hΓ).trans (e hΓ),
    fun h q r Γ hΓ => (h q r Γ hΓ).trans (e hΓ).symm⟩

end Selberg.NewTrace
