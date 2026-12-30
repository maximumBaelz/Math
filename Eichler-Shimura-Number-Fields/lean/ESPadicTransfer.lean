import ESFrobeniusRoot
import ESFDegreeMultiple

/-!
# Lifting absolute Frobenius powers through a local Galois reading

On prime-to-p roots of unity the defining norm inequality determines
the action exactly. This places the conjugated automorphism in the
specified subgroup of the local Galois group times the integers.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
open NumberField Matrix
open LocalCorrespondence (LF lf)
open LocalCorrespondence.LF (deg)
open PadicHodge
open MainClauses.ArithmeticGeometry.Place (IsLocalGaloisReading)
open MainClauses.ArithmeticGeometry.Ring (HasDegree)
open scoped Classical
namespace NumberFieldES.Ramification

variable {x : LF} {p f n : ℕ} [Fact p.Prime]
  {R : Gal(x.Kb/x.K) →* GL (Fin n) (PadicAlgCl p)}
  {e : x.Kb ≃+* PadicAlgCl p} {K : PadicCoeffField p}
  {ρ : Γ p → GL (Fin n) (PadicAlgCl p)} {g : Γ p}

private theorem arithmetic_generator (hΦ : ∃ Φ : x.W, deg Φ = -1) :
    ∃ y : Gal(x.Kb/x.K) × Multiplicative ℤ,
      y.2 = .ofAdd 1 ∧ ∀ (z : x.Kb) (m : ℕ), 0 < m → z ^ x.q ^ m = z → y.1 z = z ^ x.q := by
  by_contra h
  have hempty : x.W ≤ ⊥ :=
    (Subgroup.closure_le _).mpr fun y hy => (h ⟨y,hy⟩).elim
  obtain ⟨Φ,hΦ⟩ := hΦ
  have he : Φ = 1 := Subtype.ext (Subgroup.mem_bot.mp (hempty Φ.property))
  rw [he] at hΦ
  exact (show (0 : ℤ) ≠ -1 by decide) hΦ

/-- Membership in the Weil subgroup for any nonnegative power of
arithmetic Frobenius, with no choice of a preferred lift. -/
theorem local_weil_mem (hΦ : ∃ Φ : x.W, deg Φ = -1)
    (σ : Gal(x.Kb/x.K)) (d : ℕ)
    (hσ : ∀ (z : x.Kb) (m : ℕ), 0 < m → z ^ x.q ^ m = z → σ z = z ^ x.q ^ d) :
    (σ, Multiplicative.ofAdd (d : ℤ)) ∈ x.W := by
  obtain ⟨y,hy,hyz⟩ := arithmetic_generator hΦ
  have hyW : y ∈ x.W := Subgroup.subset_closure ⟨hy,hyz⟩
  let w := (σ, Multiplicative.ofAdd (d : ℤ))
  let c := (y ^ d)⁻¹ * w
  have hdeg : c.2 = 1 := by
    apply Multiplicative.toAdd.injective
    simp [c, w, hy]
  have hfix (z : x.Kb) (m : ℕ) (hm : 0 < m) (hz : z ^ x.q ^ m = z) :
      c.1 z = z := by
    have hpow (i : ℕ) : (y ^ i).1 z = z ^ x.q ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', Prod.fst_mul, AlgEquiv.mul_apply, ih, map_pow, hyz z m hm hz,
          ← pow_mul, pow_succ']
    change (y ^ d).1⁻¹ (σ z) = z
    rw [hσ z m hm hz, ← hpow d]
    exact (y ^ d).1.symm_apply_apply z
  have hj : y * c ∈ x.W := by
    apply Subgroup.subset_closure
    refine ⟨by rw [Prod.snd_mul, hdeg, mul_one, hy], ?_⟩
    intro z m hm hz
    rw [Prod.fst_mul, AlgEquiv.mul_apply, hfix z m hm hz]
    exact hyz z m hm hz
  have hc : c ∈ x.W := by
    simpa using x.W.mul_mem (x.W.inv_mem hyW) hj
  simpa [c,w] using x.W.mul_mem (x.W.pow_mem hyW d) hc

theorem local_conjugate (read : IsLocalGaloisReading R e K ρ)
    (hg : g ∈ K.fixingSubgroup) :
    ∃ σ : Gal(x.Kb/x.K), ∀ z, e (σ z) = g (e z) := by
  let σ : Gal(x.Kb/x.K) := {
    __ := (e.trans g.toRingEquiv).trans e.symm
    commutes' := by
      intro a
      have ha : e (algebraMap x.K x.Kb a) ∈ K := (read.range _).mpr ⟨a,rfl⟩
      change e.symm (g (e (algebraMap x.K x.Kb a))) = _
      rw [(K.mem_fixingSubgroup_iff g).mp hg _ ha, e.symm_apply_apply] }
  refine ⟨σ,fun z => ?_⟩
  change e (e.symm (g (e z))) = _
  rw [e.apply_symm_apply]

/-- The equality p^f = q^d converts the absolute degree f to the
degree d relative to the given base field. -/
theorem padic_lift_of_power (hΦ : ∃ Φ : x.W, deg Φ = -1)
    (read : IsLocalGaloisReading R e K ρ)
    (hg : g ∈ K.fixingSubgroup) (hf : HasDegree g f 0)
    {a d : ℕ} (ha : 0 < a) (hq : x.q = p ^ a) (hd : f = a * d) :
    ∃ w : x.W, (∀ z, e (w.1.1 z) = g (e z)) ∧ deg w = (d : ℤ) := by
  obtain ⟨σ,hσ⟩ := local_conjugate read hg
  refine ⟨⟨(σ, .ofAdd (d : ℤ)),local_weil_mem hΦ σ d ?_⟩, hσ, rfl⟩
  intro z m hm hz
  by_cases h0 : z = 0
  · have hpos : 0 < x.q ^ d := by rw [hq]; exact pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
    rw [h0, map_zero, zero_pow hpos.ne']
  have hne : e z ≠ 0 := (map_ne_zero_iff e e.injective).mpr h0
  have hpos : 0 < p ^ (a * m) := pow_pos (Fact.out : p.Prime).pos _
  have hh : (e z) ^ (p ^ (a*m) - 1) = 1 := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_mul, ← hq, ← map_pow, hz, one_mul]
  apply e.injective
  rw [hσ, map_pow, hq, ← pow_mul, ← hd]
  exact PhiDescent.on_root (Nat.mul_pos ha hm) hh hf

/-- On the algebraic closure of the local field, a nonnegative p-adic
degree gives a Weil element with its relative degree and residue power. -/
theorem padic_lift_for_multiple
    (hm : ∃ a : ℕ, 0 < a ∧ Ideal.absNorm x.v.asIdeal = p ^ a ∧ a ∣ f)
    (read : IsLocalGaloisReading R e K ρ)
    (hg : g ∈ K.fixingSubgroup) (hf : HasDegree g f 0) :
    ∃ w : x.W, (∀ z, e (w.1.1 z) = g (e z)) ∧
      (p : Qp p)^f = (Ideal.absNorm x.v.asIdeal : Qp p) ^ (deg w).toNat ∧ 0 ≤ deg w := by
  obtain ⟨a,ha,hq,d,hd⟩ := hm
  have hΦ : ∃ Φ : x.W, deg Φ = -1 := (Results.words.2.1.2.1.1 x).2.2
  obtain ⟨w,hw,hdeg⟩ := padic_lift_of_power hΦ read hg hf ha hq hd
  refine ⟨w, hw, ?_, by rw [hdeg]; omega⟩
  rw [hdeg, Int.toNat_natCast, hq, Nat.cast_pow, hd, pow_mul]

/-- A p-adic Galois element acts through the same local Weil group used
by the Fontaine comparison. The absolute degree is measured with p and
the relative degree with the cardinality of the residue field. -/
theorem padic_lift (above : (p : 𝓞 x.F) ∈ x.v.asIdeal)
    (read : IsLocalGaloisReading R e K ρ)
    (hg : g ∈ K.fixingSubgroup) (hf : HasDegree g f 0) :
    ∃ w : x.W, (∀ z, e (w.1.1 z) = g (e z)) ∧
      (p : Qp p)^f = (Ideal.absNorm x.v.asIdeal : Qp p) ^ (deg w).toNat ∧ 0 ≤ deg w :=
  padic_lift_for_multiple (degree_multiple above read hg hf) read hg hf

end NumberFieldES.Ramification
#print axioms NumberFieldES.Ramification.local_weil_mem
#print axioms NumberFieldES.Ramification.local_conjugate
#print axioms NumberFieldES.Ramification.padic_lift_of_power
#print axioms NumberFieldES.Ramification.padic_lift_for_multiple
#print axioms NumberFieldES.Ramification.padic_lift