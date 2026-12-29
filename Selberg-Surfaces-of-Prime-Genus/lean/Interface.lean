import InterfaceHecke

set_option autoImplicit false
noncomputable section
namespace Interface

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff Topology

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : Fill.Form} {μ : ℝ}

open FiniteCoverTheory.Statement (IsMaassEigenform)
open Quarter (maassHecke)

/-- Simultaneous good-prime eigenvalues in the classical upper-half-plane
presentation. The auxiliary coefficient function is zero off good primes. -/
theorem eigenform_restrict (h : Fill.Cusp χ f μ)
    (hg : ∀ l : Fill.Good N, ∃ c : ℂ, ∀ z : ℍ, Fill.op χ l f z = c * f z) :
    ∃ a : ℕ → ℂ, IsMaassEigenform χ (μ : ℂ) (restrict f) a := by
  choose c hc using hg
  let a (p : ℕ) : ℂ := if hp : p.Prime ∧ ¬p ∣ N then c ⟨p,hp⟩ else 0
  refine ⟨a, cusp_restrict h, restrict_ne h, ?_⟩
  intro p hp hd z
  rw [divided_prime hp, show a p = c ⟨p,hp,hd⟩ from dite_eq_left ⟨hp,hd⟩]
  exact hc ⟨p,hp,hd⟩ z

/-- Eigenforms alone suffice for the non-strict gap. -/
theorem spectral (s : EigenformsClause χ) (h : Fill.Cusp χ f μ)
    (hg : ∀ l : Fill.Good N, ∃ c : ℂ, ∀ z : ℍ, Fill.op χ l f z = c * f z) :
    ∃ t : ℝ, μ = 1/4 + t^2 := by
  obtain ⟨a, ha⟩ := eigenform_restrict h hg
  obtain ⟨t, he, _⟩ := (s (restrict f) a _).mp ha
  refine ⟨t, Complex.ofReal_injective ?_⟩
  simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_pow] using he

/-- Only the bad-prime alternative of Eigenvalues is needed at the endpoint. -/
theorem endpoint (u : Eigenvalues χ) (h : Fill.Cusp χ f (1/4))
    {p : ℕ} (hp : p.Prime) (hd : p ∣ N) {c : ℂ}
    (he : maassHecke χ p (restrict f) = c • restrict f) :
    c = 0 ∨ ∃ m : ℕ, 0 < m ∧ c ^ m = 1 := by
  have hm := (alg χ _ _).mp (cusp_restrict h)
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hm
  obtain ⟨m, hmpos, hpr, _⟩ := u _ hm (restrict_ne h)
  rcases (hpr p c hp he).2 hd with h0|ht
  · exact Or.inl h0
  · exact Or.inr ⟨m, hmpos, ht⟩

theorem fillInputS (g : Forms) : Fill.InputS := by
  intro M ψ F r hM h hg
  exact spectral (g M hM ψ).1 h hg

theorem inputS (g : Forms) : Selberg.InputS := by
  intro M F r hM h hg
  apply spectral (g M hM 1).1 (trivial_cusp h)
  intro l
  obtain ⟨c, hc⟩ := hg l.val l.property.1 l.property.2
  refine ⟨c, fun z => ?_⟩
  rw [← good_prime, (prime_equation l.property.1).mp hc]
  rfl

theorem inputU (g : Forms) : Selberg.InputU := by
  intro M p F c hM hp hd h he
  exact endpoint (g M hM 1).2 (trivial_cusp h) hp hd ((prime_equation hp).mp he)

/-- All three local input types follow from the two projected fields.
This is an implication, not a recheck of gln's proof of those fields. -/
theorem inputs (g : Forms) : Selberg.InputS ∧ Selberg.InputU ∧ Fill.InputS :=
  ⟨inputS g, inputU g, fillInputS g⟩

end Interface
