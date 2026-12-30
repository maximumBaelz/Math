import ESInertialTrace
import ESMain

/-!
# Positive conductor at potentially good places

Only potential good reduction, the determinant and the local compatibility
of the matching are used here. The argument does not use a common matrix
block on the special fibre or an abelian action of the decomposition group.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Matrix Polynomial
open CharactersWithLocalConditions (Fld Qb)
open WeilDeligneTheory (ptV WeilDeligneRep₂ LocalInertiaGroup)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AutomorphicTensorProduct (CF)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open scoped Classical

namespace NumberFieldES.Conductor

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a p : ℕ} {ℓ : ℕ} [Fact ℓ.Prime]

private theorem transfer_without_commutativity
    {V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2} {i : ℂ →+* PadicAlgCl ℓ}
    (iso : V.Iso (U.map i)) (hn : V.N = 0)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (V.ρ w).det = 1) :
    U.N = 0 ∧ ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1 := by
  obtain ⟨X,e,f⟩ := iso
  have inj : Function.Injective (i.mapMatrix :
      Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := by
    intro A B h
    ext j r
    exact i.injective (congrArg (fun M => M j r) h)
  refine ⟨?_, ?_⟩
  · apply inj
    rw [map_zero]
    apply X.isUnit.mul_left_inj.mp
    change _ = i.mapMatrix U.N * X.val at e
    simpa [hn] using e.symm
  · intro u hu
    have hh := congrArg Matrix.det (f u)
    rw [det_mul, det_mul, hd u hu, mul_one] at hh
    change _ = (i.mapMatrix (U.ρ u)).det * _ at hh
    apply i.injective
    rw [map_one, RingHom.map_det]
    exact mul_right_cancel₀ (Units.ne_zero X.det) (hh.symm.trans (one_mul _).symm)

theorem potential_parameter (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π)
    (good : PotentiallyGoodAt P.A v) :
    ∃ U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2, IsRec (motivic π) v U ∧ U.N = 0 ∧
      ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1 := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex, loc, _⟩ := h.2.2.2.1 k
  obtain ⟨ℓ, hℓ, away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨ι⟩ := ex.complex ℓ
  obtain ⟨c⟩ := ex.closure
  obtain ⟨d,hd⟩ := (ex.form P).2.1
  let lam := ι.symm.toRingHom.comp P.E.subtype
  obtain ⟨n,t,ht⟩ := ((ex.part P d ℓ hd).2 lam).2
  have hrk := ((loc P π hP).2 ℓ lam c n d t ht).1.trans hp.1
  subst n
  have hl := ((loc P π hP).1 v).2
  obtain ⟨⟨V,hV⟩,⟨U,hU⟩,e⟩ := hl.weilDeligne ℓ lam c 2 d t ht
  have iso := e ι.symm (fun _ => rfl) V U hV hU
  have att := (hV.resolve_right (fun h => away h.1)).2
  let T := cohomology c t.toMonoidHom
  have hf : ∀ g ∈ J (ptV k v), ∃ n : ℕ, 0 < n ∧ (matrixOf T g)^n = 1 := by
    intro g hg
    obtain ⟨u, hu, hgu⟩ := matrixOf_inertia_lift T g hg
    obtain ⟨n,hn,he⟩ := torsion_all P ℓ ι d t ht v away good c u hu
    refine ⟨n,hn,?_⟩
    rw [hgu, ← Units.val_pow_eq_pow_val, he]
    rfl
  obtain ⟨zero,formula⟩ := inertia_formula att hf (matrix_inertia_pow T)
  refine ⟨U, hU, transfer_without_commutativity (k := k) (v := v) iso zero ?_⟩
  intro w hw
  obtain ⟨u, hu, eu⟩ := matrixOf_inertia_lift T w.val hw
  refine (congrArg Matrix.det ((formula w hw).trans eu)).trans ?_
  have hm : (ptV k v).P.IsMaximal := (ptV k v).max
  have ho : (ptV k v).P.LiesOver v.asIdeal := ⟨(ptV k v).ov.symm⟩
  exact ESDeter.det_cohomology_inertia ESDeter.finite_chebotarev Frobenius.gln_frobenius
    (h.1.2 k).toCorrespondenceFinite h.2.2.1 hp (ESDeter.trivialCentral_of_isCC hp.2.1 hω)
    hP lam ht c away u hu

/-- There is no restriction on the index of the endomorphism algebra here. -/
theorem potential_bad (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π)
    (good : PotentiallyGoodAt P.A v) (ha : FormExponent π v a) (hpos : a ≠ 0) :
    (∀ R : P.E[X], (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s =
      R.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) → R = 1) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 k) ∈ v.asIdeal →
      ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E → a = 2) := by
  obtain ⟨U,hr,hn,hd⟩ := potential_parameter hp hω hP good
  obtain ⟨ex, loc, _⟩ := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k
  let _ : NumberField P.E := (ex.form P).1
  exact ⟨fun R hR => motivic_bad_inverse hp.1 U hr hn hd ha hpos R hR,
    fun _ hprim hv hnd => positive_two hP (((loc P π hP).1 v).2) hp.1 U hr hn hd ha hpos hprim hv hnd⟩

theorem index_two_bad {I : Ideal (𝓞 k)} {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    (hp : ParallelTwo π) (hω : Trivial π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (stage : IntegralStage P v) (hpos : orderAt I v ≠ 0) :
    (∀ R : P.E[X], (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s =
      R.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) → R = 1) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 k) ∈ v.asIdeal →
      ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E → orderAt I v = 2) := by
  obtain ⟨hP,_,_,_,idx,_,_,_,hdim,_⟩ := h.matched
  have good := potentially_good M idx hdim (stage.toSemistable M idx)
  exact potential_bad hp hω hP good (h.exactIdeal.2 v) hpos

/-- A bad exponent other than two, at a residue characteristic excluded by
the coefficient field, forces index one already at the integral stage. -/
theorem index_one_of_exceptional_exponent {d : ℕ} {I : Ideal (𝓞 k)}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    (hp : ParallelTwo π) (hω : Trivial π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D) (stage : IntegralStage P v) (hpos : orderAt I v ≠ 0)
    (hprim : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hn : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E) (hex : orderAt I v ≠ 2) : d = 1 := by
  have hd : d = 1 ∨ d = 2 := h.matched.2.2.2.2.2.2.1
  apply hd.resolve_right
  intro hd'
  subst d
  exact hex ((index_two_bad hp hω h M stage hpos).2 p hprim hv hn)

theorem index_two_large_prime {I : Ideal (𝓞 k)}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    (hp : ParallelTwo π) (hω : Trivial π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (stage : IntegralStage P v) (hpos : orderAt I v ≠ 0)
    (hprim : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hlarge : 2 * Module.finrank ℚ P.E + 1 < p) : orderAt I v = 2 := by
  let _ : NumberField P.E := h.matched.2.2.1
  apply (index_two_bad hp hω h M stage hpos).2 p hprim hv
  intro hd
  have hp' : 0 < 2 * Module.finrank ℚ P.E := Nat.mul_pos (by decide) Module.finrank_pos
  have := Nat.le_of_dvd hp' hd
  omega

end NumberFieldES.Conductor
