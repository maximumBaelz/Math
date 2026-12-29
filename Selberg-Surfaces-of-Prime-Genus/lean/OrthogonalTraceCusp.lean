import OrthogonalTraceKernel
import TwistedCusps

/-! The trace of a cuspidal eigenfunction is either zero or a lower-level
cuspidal eigenfunction of exactly the same eigenvalue. Thus it suffices to
test orthogonality against the corresponding lower-level eigenspace. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.NewTrace

open UpperHalfPlane CongruenceSubgroup Fill.Lift Fill.Lift.Slash
variable {q r : ℕ} {s : Option (Fin q) → Modular} {f : TestFn} {μ : ℝ}

private def traceForm (s : Option (Fin q) → Modular) (f : TestFn) : TestFn :=
  ∑ i, f ∘ mob (s i)

private theorem traceForm_apply (s : Option (Fin q) → Modular) (f : TestFn) (z : ℍ) :
    traceForm s f z = traceSum s (fun w : ℍ => f w) z := by
  simp only [traceForm, Finset.sum_apply, Function.comp_apply, mob_eq, traceSum]

private theorem trace_regular (hf : Cusp (q*r) f μ) (s : Option (Fin q) → Modular) :
    RegularAt (q*r) μ (traceForm s f) := by
  have one (i : Option (Fin q)) : RegularAt (q*r) μ (f ∘ mob (s i)) := by
    refine ⟨smooth_pull _ hf.1.1, eigen_pull _ hf.1.1 hf.1.2.2, ?_, ?_⟩
    · obtain ⟨C,hC⟩ := hf.2.2.1
      exact ⟨C, fun z => by rw [Function.comp_apply, mob_eq]; exact hC _⟩
    · intro g y hy
      have e : slice (f ∘ mob (s i)) g hy = slice f (s i * g) hy := by
        funext x
        rw [slice, Function.comp_apply, mob_eq, slice, mul_smul]
      rw [e]
      exact hf.2.2.2 _ _ _
  have all (t : Finset (Option (Fin q))) :
      RegularAt (q*r) μ (∑ i ∈ t, f ∘ mob (s i)) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact RegularAt.zero
    | @insert i t hi ih => rw [Finset.sum_insert hi]; exact (one i).add ih
  exact all Finset.univ

private theorem trace_cusp (hq : q.Prime) (hqr : ¬ q ∣ r) (hs : Representatives q r s)
    (hf : Cusp (q*r) f μ) {x : ℍ} (hx : traceForm s f x ≠ 0) :
    Cusp r (traceForm s f) μ := by
  have hreg := trace_regular hf s
  have hinv : ∀ g : Modular, (r : ℤ) ∣ g 1 0 → ∀ z : ℍ,
      traceForm s f (g • z : ℍ) = traceForm s f z := by
    intro g hg z
    rw [traceForm_apply, traceForm_apply]
    exact (trace_level_test hs (cusp_level_test hf)).inv g
      (Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg)) z
  exact ⟨⟨hreg.sm,⟨x,hx⟩,hreg.eig⟩,hinv,hreg.bd,
    short_period (M := r) ⟨q,hq,hqr⟩ hreg.sm hreg.cusp (fun g hg => hinv g hg.2.1)⟩

/-- Orthogonality to cusp eigenfunctions pulled back from the lower level.
The Petersson pairing is evaluated on the common principal cover. -/
def CuspOrthogonal (q r : ℕ) (μ : ℝ) (F : ℍ → ℂ) : Prop :=
  ∀ u : TestFn, Cusp r u μ → petersson (q*r) F (fun z : ℍ => u z) = 0

theorem kernel_of_cusp_orthogonal (hq : q.Prime) (hqr : ¬ q ∣ r) (hN : 2 < q*r)
    (hf : Cusp (q*r) f μ) (ho : CuspOrthogonal q r μ (fun z : ℍ => f z)) :
    Kernel q r (fun z => f z) := by
  intro s hs z
  by_contra hz
  have hx : traceForm s f z ≠ 0 := by rw [traceForm_apply]; exact hz
  have he := ho _ (trace_cusp hq hqr hs hf hx)
  simp only [traceForm_apply] at he
  exact hz (trace_zero_of_pairing hN hs (cusp_level_test hf) he z)

theorem cusp_orthogonal_of_kernel (hN : 2 < q*r) (hs : Representatives q r s)
    (hf : Cusp (q*r) f μ) (hk : Kernel q r (fun z => f z)) :
    CuspOrthogonal q r μ (fun z : ℍ => f z) :=
  fun _ hu => orthogonal_of_kernel hN hs (cusp_level_test hf) hk _ (cusp_level_test hu)

end Selberg.NewTrace
