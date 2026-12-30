import ESNormCriterion

/-!
The inertial determinant is one before passing to any field of good
reduction. The exponential factor of the monodromy operator has determinant
one even when the operator itself is nonzero.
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

private theorem exp_two_monodromy {K : Type} [Field K] [CharZero K]
    {A : Matrix (Fin 2) (Fin 2) K} (ha : IsNilpotent A) (t : K) :
    IsNilpotent.exp (t • A) = 1 + t • A := by
  have hn : IsNilpotent (Matrix.toLinAlgEquiv' A) := ha.map Matrix.toLinAlgEquiv'
  have h2 : A ^ 2 = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow, map_zero]
    simpa [hn.charpoly_eq_X_pow_finrank] using (Matrix.toLinAlgEquiv' A).aeval_self_charpoly
  have h2' : (t • A) ^ 2 = 0 := by rw [_root_.smul_pow, h2, smul_zero]
  simp [IsNilpotent.exp_eq_sum h2', Finset.sum_range_succ]


theorem exp_nil_det {K : Type} [Field K] [CharZero K]
    {A : Matrix (Fin 2) (Fin 2) K} (ha : IsNilpotent A) (t : K) :
    (IsNilpotent.exp (t • A)).det = 1 := by
  rw [exp_two_monodromy ha]
  have hnil : IsNilpotent (-(t • A)) := by
    obtain ⟨n,hn⟩ := ha
    exact ⟨n, by rw [← neg_smul, _root_.smul_pow, hn, smul_zero]⟩
  have hn : IsNilpotent (Matrix.toLinAlgEquiv' (-(t • A))) := hnil.map Matrix.toLinAlgEquiv'
  have he := hn.charpoly_eq_X_pow_finrank
  rw [show Matrix.toLinAlgEquiv' (-(t • A)) = (-(t • A)).toLin' from rfl, Matrix.charpoly_toLin'] at he
  have hh := congrArg (fun p : K[X] => p.eval 1) he
  simpa only [Matrix.eval_charpoly, map_one, sub_neg_eq_add, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow] using hh

theorem any_inertial_det {x : WeilDeligneTheory.Pt}
    {r : CharactersWithLocalConditions.G → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)}
    {V : WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ x.k x.P ℂ 2} {i : ℂ →+* PadicAlgCl ℓ}
    (iso : V.Iso (U.map i))
    (att : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P r V)
    (hd : ∀ w : x.W, w.val ∈ J x → (r w).det = 1) :
    ∀ w : x.W, w.val ∈ J x → (U.ρ w).det = 1 := by
  obtain ⟨F,t,_,_,e⟩ := att
  obtain ⟨X,_,f⟩ := iso
  intro u hu
  have he := e 0 u.val hu u (by simp)
  have hdet := congrArg Matrix.det he
  rw [det_mul, exp_nil_det V.nil, mul_one, hd u hu] at hdet
  have hh := congrArg Matrix.det (f u)
  rw [det_mul, det_mul, ← hdet, mul_one] at hh
  change _ = (i.mapMatrix (U.ρ u)).det * _ at hh
  apply i.injective
  rw [map_one, RingHom.map_det]
  exact mul_right_cancel₀ (Units.ne_zero X.det) (hh.symm.trans (one_mul _).symm)

theorem any_parameter (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π) :
    ∃ U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2, IsRec (motivic π) v U ∧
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
  refine ⟨U, hU, any_inertial_det (x := ptV k v) iso att ?_⟩
  intro w hw
  obtain ⟨u, hu, eu⟩ := matrixOf_inertia_lift T w.val hw
  refine (congrArg Matrix.det eu).trans ?_
  have hm : (ptV k v).P.IsMaximal := (ptV k v).max
  have ho : (ptV k v).P.LiesOver v.asIdeal := ⟨(ptV k v).ov.symm⟩
  exact ESDeter.det_cohomology_inertia ESDeter.finite_chebotarev Frobenius.gln_frobenius
    (h.1.2 k).toCorrespondenceFinite h.2.2.1 hp (ESDeter.trivialCentral_of_isCC hp.2.1 hω)
    hP lam ht c away u hu


/-- This only asserts commutativity of the Weil action. No restriction on
monodromy and no reduction-theoretic hypotheses enter the proof. -/
theorem numerical_weil (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π)
    (hp' : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E)
    (hex : NoInversion (Ideal.absNorm v.asIdeal) (Module.finrank ℚ P.E)) :
    ∃ U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2, IsRec (motivic π) v U ∧
      ∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a := by
  obtain ⟨U, hr, hd⟩ := any_parameter (v := v) hp hω hP
  exact ⟨U, hr, numerical_comm hP hp.1 U hr hd hp' hv hnd hex⟩

#print axioms numerical_weil
#print axioms exp_nil_det
#print axioms any_inertial_det
#print axioms any_parameter
end NumberFieldES.Conductor
end
