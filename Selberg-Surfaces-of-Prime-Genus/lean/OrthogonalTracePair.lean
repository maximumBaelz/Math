import OrthogonalTraceArea

/-! The trace is adjoint to pullback from the lower level.
Both Petersson integrals use the same principal congruence cover. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.NewTrace

open MeasureTheory UpperHalfPlane CongruenceSubgroup Fill.Surface Set Filter
open scoped MatrixGroups ComplexConjugate

variable {q r N : ℕ} {s : Option (Fin q) → Modular} {F H : ℍ → ℂ}

/-- Bounded continuous tests on the indicated Γ₀ quotient. -/
structure LevelTest (N : ℕ) (F : ℍ → ℂ) : Prop where
  cont : Continuous F
  bound : ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C
  inv : ∀ g ∈ Gamma0 N, ∀ z : ℍ, F (g • z) = F z

theorem cusp_level_test {f : TestFn} {μ : ℝ} (hf : Cusp N f μ) :
    LevelTest N (fun z : ℍ => f z) :=
  ⟨hf.1.1.continuousOn.comp_continuous continuous_coe (fun z => z.im_pos),
    hf.2.2.1,fun g hg => hf.2.1 g ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (Gamma0_mem.mp hg))⟩

theorem LevelTest.principal (h : LevelTest r H) (hr : r ∣ N)
    (g : Modular) (hg : g ∈ Gamma N) (z : ℍ) : H (g • z) = H z := by
  apply h.inv
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (Int.natCast_dvd_natCast.mpr hr).trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma_mem.mp hg).2.2.1)

/-- Pull both factors to Γ(N) before pairing, with no scalar normalization. -/
def petersson (N : ℕ) (F H : ℍ → ℂ) : ℂ :=
  ∫ z, F z * conj (H z) ∂area N

/-- Orthogonality to the first lower-level copy. -/
def OldOrthogonal (q r : ℕ) (F : ℍ → ℂ) : Prop :=
  ∀ H : ℍ → ℂ, LevelTest r H → petersson (q*r) F H = 0

theorem petersson_branch (hN : 2 < q*r) (hf : LevelTest (q*r) F)
    (hh : LevelTest r H) (g : Modular) (hg : g ∈ Gamma0 r) :
    petersson (q*r) (fun z => F (g • z)) H = petersson (q*r) F H := by
  have e := modular_area_integral hN g (fun z => F z * conj (H z)) (by
    intro γ hγ z
    rw [hf.principal (dvd_refl _) γ hγ, hh.principal (dvd_mul_left _ _) γ hγ])
  simp only [hh.inv g hg] at e
  exact e

def traceSum (s : Option (Fin q) → Modular) (F : ℍ → ℂ) (z : ℍ) :=
  ∑ i, F (s i • z)

private theorem trace_invariant (hs : Representatives q r s) (hf : LevelTest (q*r) F)
    (g : Modular) (hg : g ∈ Gamma0 r) (z : ℍ) :
    traceSum s F (g • z) = traceSum s F z := by
  choose σ hσ using fun i => (hs.2 (s i * g) ((Gamma0 r).mul_mem (hs.1 i) hg)).exists
  have inj : Function.Injective σ := by
    intro i j hij
    have he := (Gamma0 (q*r)).mul_mem (hσ i) ((Gamma0 (q*r)).inv_mem (hσ j))
    rw [hij] at he
    have h : s i * (s j)⁻¹ ∈ Gamma0 (q*r) := by
      convert he using 1
      group
    exact (hs.2 (s i) (hs.1 i)).unique (by simp) h
  let e := Equiv.ofBijective σ ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have he (i : Option (Fin q)) : F (s i • g • z) = F (s (e i) • z) := by
    have ht := hf.inv _ (hσ i) (s (σ i) • z)
    rw [mul_smul,inv_smul_smul,mul_smul] at ht
    exact ht
  unfold traceSum
  simp_rw [he]
  exact Equiv.sum_comp e (fun i => F (s i • z))

theorem trace_level_test (hs : Representatives q r s) (hf : LevelTest (q*r) F) :
    LevelTest r (traceSum s F) := by
  refine ⟨?_,?_,trace_invariant hs hf⟩
  · exact continuous_finsetSum _ fun i _ => hf.cont.comp (continuous_const_smul ((s i).mapGL ℝ))
  · obtain ⟨C,hC⟩ := hf.bound
    refine ⟨∑ _i : Option (Fin q), C,fun z => ?_⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hC _)

theorem petersson_trace (hN : 2 < q*r) (hs : Representatives q r s)
    (hf : LevelTest (q*r) F) (hh : LevelTest r H) :
    petersson (q*r) (traceSum s F) H =
       (Fintype.card (Option (Fin q)) : ℂ) * petersson (q*r) F H := by
  let : NeZero (q*r) := ⟨by omega⟩
  have hi (i : Option (Fin q)) : Integrable (fun z => F (s i • z) * conj (H z)) (area (q*r)) := by
    have hc : Continuous (fun z : ℍ => F (s i • z)) :=
      hf.cont.comp (continuous_const_smul ((s i).mapGL ℝ))
    obtain ⟨A,ha⟩ := hf.bound
    obtain ⟨B,hb⟩ := hh.bound
    refine Integrable.of_bound (hc.mul hh.cont.star).aestronglyMeasurable (A*B) ?_
    apply Eventually.of_forall
    intro z
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha z))
  calc
    _ = ∑ i, petersson (q*r) (fun z => F (s i • z)) H := by
      unfold petersson traceSum
      simp_rw [Finset.sum_mul]
      exact integral_finsetSum _ (fun i _ => hi i)
    _ = _ := by
      simp_rw [fun i => petersson_branch hN hf hh (s i) (hs.1 i)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Selberg.NewTrace
