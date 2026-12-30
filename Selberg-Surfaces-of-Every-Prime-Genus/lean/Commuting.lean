import CommutingSums

/-! Commutativity of the prime Hecke endomorphisms on an entire eigenspace.
Only the prime action formula, the mixed relation with diamonds and the
translation at infinity are used. Injectivity is on the upper half-plane. -/
set_option autoImplicit false
noncomputable section
open UpperHalfPlane
namespace Fill.Lift.PreSpace

variable {M : ℕ} {μ : ℝ} (P : PreSpace M μ)

theorem form_period (v : P.V) (z : ℍ) (n : ℕ) :
    P.form v ((z:ℂ)+n) = P.form v z := by
  let := P.grp
  let := P.vec
  by_cases h : v = 0
  · rw [h, map_zero]
    rfl
  have hg : gammaOne M (tau n) := by simp [gammaOne,tau]
  have he := (P.cusp v h).2 _ hg z
  rw [action] at he
  simpa [tau] using he

theorem form_ext {v w : P.V} (e : ∀ z : ℍ, P.form v z = P.form w z) : v = w := by
  let := P.grp
  let := P.vec
  by_contra h
  obtain ⟨z,hz⟩ := (P.cusp (v-w) (sub_ne_zero.mpr h)).1.2.1
  apply hz
  rw [map_sub, Pi.sub_apply, e z, sub_self]

theorem composed (i j : Good M) (h : Nat.Coprime i.val j.val) (v : P.V) (z : ℍ) :
    P.form (P.T i (P.T j v)) z =
      (Real.sqrt (i.val:ℝ) : ℂ)⁻¹ * (Real.sqrt (j.val:ℝ) : ℂ)⁻¹ *
       (P.form (P.D (primeUnit j * primeUnit i) v) ((j.val:ℂ)*(i.val*z)) +
        (∑ b ∈ Finset.range j.val, P.form (P.D (primeUnit i) v) ((i.val*(z:ℂ)+b)/j.val)) +
        (∑ b ∈ Finset.range i.val, P.form (P.D (primeUnit j) v) ((j.val*(z:ℂ)+b)/i.val)) +
        ∑ k ∈ Finset.range (i.val*j.val), P.form v (((z:ℂ)+k)/↑(i.val*j.val))) := by
  let := P.grp
  let := P.vec
  have hi := i.property.1.pos
  have hj := j.property.1.pos
  have mix : P.D (primeUnit i) (P.T j v) = P.T j (P.D (primeUnit i) v) := by
    rw [← Module.End.mul_apply, (P.mixed (primeUnit i) j).eq, Module.End.mul_apply]
  have a := P.hecke j (P.D (primeUnit i) v) (dilate hi z)
  have b (k : ℕ) := P.hecke j v (down hi z k)
  simp only [down, dilate, coe_mk] at a b
  rw [P.hecke, mix, a, map_mul, Module.End.mul_apply]
  simp only [b, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [upper_lower hj hi h.symm _ (P.form_period _) z, lower_lower hi _ z]
  ring

theorem comm (i j : Good M) : Commute (P.T i) (P.T j) := by
  let := P.grp
  let := P.vec
  by_cases e : i = j
  · rw [e]
  have h := (Nat.coprime_primes i.property.1 j.property.1).mpr
    (show i.val ≠ j.val from fun h => e (Subtype.ext h))
  apply LinearMap.ext
  intro v
  apply P.form_ext
  intro z
  rw [Module.End.mul_apply, Module.End.mul_apply, P.composed i j h, P.composed j i h.symm,
    mul_comm (primeUnit j) (primeUnit i), mul_comm i.val j.val,
    mul_left_comm (j.val:ℂ) (i.val:ℂ) (z:ℂ)]
  ring

def toSpace : Space M μ where
  V := P.V
  grp := P.grp
  vec := P.vec
  finite := P.finite
  form := P.form
  cusp := P.cusp
  complete := P.complete
  D := P.D
  T := P.T
  comm := P.comm
  mixed := P.mixed
  slash := P.slash
  hecke := P.hecke

end Fill.Lift.PreSpace
