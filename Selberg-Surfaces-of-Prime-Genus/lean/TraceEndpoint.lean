import TraceAction
import Fricke
import AOrderCompact
set_option autoImplicit false
noncomputable section
namespace Selberg
open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff
namespace NewTrace

variable {q r : ℕ} {a b : ℤ} {f u : TestFn} {μ : ℝ}

/-- At a prime dividing the level exactly once, use the intersection of
the two old-level trace kernels to specify the new subspace. -/
def NewAt (q r : ℕ) (v : TestFn) : Prop :=
  Kernel q r (fun z => v z) ∧ ∃ (a b : ℤ) (h : (q:ℤ)*a-(r:ℤ)*b=1) (hq : 0 < q),
    Kernel q r (fun z => v (Fricke.w q r a b h hq z))

def NewSpectrum (q r : ℕ) : Set ℝ :=
  {μ : ℝ | 0 < μ ∧ ∃ f, Cusp (q*r) f μ ∧ NewAt q r f ∧ NewAt r q f}

/-- The positive spectral support part of Jacquet–Langlands, with the
newspace specified by the two degeneracy maps at each prime. -/
def Correspondence : Prop :=
  ∀ q r Γ, orderFamily q r Γ → PosSpectrum Γ = NewSpectrum q r

theorem at_bad_prime (hq : q.Prime) (hf : Cusp (q*r) f μ) (hn : NewAt q r f) :
    ∃ v c, Cusp (q*r) v μ ∧ HeckeEq (q*r) q v c ∧
      (c = (Real.sqrt q:ℂ)⁻¹ ∨ c = -(Real.sqrt q:ℂ)⁻¹) := by
  obtain ⟨hk,a,b,h,_,hw⟩ := hn
  let u : TestFn := fun z => f (Fricke.w q r a b h hq.pos (ofComplex z))
  have hu (z : ℍ) : u z = f (Fricke.w q r a b h hq.pos z) := by simp [u]
  have hu' : Kernel q r (fun z => u z) := by
    simp_rw [hu]
    exact hw
  obtain ⟨γ,hγ,he⟩ := Fricke.square h hq.pos
  have hv (z : ℍ) : f z = u (Fricke.w q r a b h hq.pos z) := by
    rw [hu,he,hf.2.1 γ hγ]
  exact bad_vector hf (Fricke.cusp h hq.pos hf hu)
    (trace_relation hq h hk hu) (trace_relation hq h hu' hv)

theorem exclude_endpoint (s : InputU) (hq : q.Prime) (hr : r.Prime) :
    (1/4:ℝ) ∉ NewSpectrum q r := by
  rintro ⟨_,v,hv,hn,_⟩
  obtain ⟨u,c,hu,he,hs⟩ := at_bad_prime hq hv hn
  exact bad_prime_non_torsion hq hs (s _ q _ _ (Nat.mul_pos hq.pos hr.pos) hq
    (dvd_mul_right q r) hu he)

/-- A family of Hecke spaces is used only below the continuous threshold. -/
def Fibres : Prop :=
  ∀ M : ℕ, 0 < M → ∀ μ : ℝ, μ < 1/4 → Nonempty (Fill.Lift.Space M μ)

theorem gap_strict (gln : Interface.Forms) (jl : Correspondence) (fd : Fibres)
    {Γ : Lattice} (hΓ : orderFamily q r Γ) (hm : μ ∈ PosSpectrum Γ) : 1/4 < μ := by
  rw [jl q r Γ hΓ] at hm
  have hp := Nat.mul_pos hΓ.1.pos hΓ.2.1.pos
  have hl : 1/4 ≤ μ := by
    obtain ⟨_,v,hv,_⟩ := hm
    exact weak hp (Interface.fillInputS gln) hv (fd _ hp μ)
  exact hl.lt_of_ne fun he => exclude_endpoint (Interface.inputU gln) hΓ.1 hΓ.2.1 (he.symm ▸ hm)

end NewTrace
end Selberg

