import ESChoices
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open WeilDeligneTheory (ptV WeilDeligneRep₂ LocalInertiaGroup WW)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open scoped Classical
namespace NumberFieldES.Upstream
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

open MainClauses.ArithmeticGeometry (IsIrreducible IsSemisimple dual)
open MainClauses.ArithmeticGeometry.Model (CompatibleAlong IsTransport)
open AutomorphicRepresentationsGL (plE)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)


open WeilDeligneTheory (Pt)
private theorem det_cast {x y : Pt} (he : x = y) (q : ℕ)
    (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (h : ∀ u : y.W, WeilDeligneTheory.deg y.k y.P u.val = -1 →
      ((he ▸ V : WeilDeligneRep₂ y.k y.P ℂ 2).ρ u).det = q) :
    ∀ u : x.W, WeilDeligneTheory.deg x.k x.P u.val = -1 → (V.ρ u).det = q := by
  subst y
  exact h

private theorem det_coefficient {x : Pt} {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    {V : WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) 2} {U : WeilDeligneRep₂ x.k x.P ℂ 2}
    (h : V.Iso (U.map ι.symm.toRingHom)) (w : x.W) :
    ((V.map ι.toRingHom).ρ w).det = (U.ρ w).det := by
  obtain ⟨X,_,f⟩ := h
  have hh := congrArg Matrix.det (f w)
  rw [det_mul,det_mul] at hh
  have hh' : (V.ρ w).det = (ι.symm.toRingHom.mapMatrix (U.ρ w)).det :=
    mul_left_cancel₀ (Units.ne_zero X.det) (hh.trans (mul_comm _ _))
  change (ι.toRingHom.mapMatrix (V.ρ w)).det = _
  rw [← RingHom.map_det, hh', ← RingHom.map_det]
  exact ι.apply_symm_apply _

theorem Linked.geometric_det (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π)
    (u : (lf v).W) (hu : deg u = -1) :
    ((ψ.fin v).ρ u).det = Ideal.absNorm v.asIdeal := by
  obtain ⟨U,hr,_,hd⟩ := Ramification.matched_parameter (v := v) hp hω hP
  have H := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex, loc, _⟩ := H.2.2.2.1 k
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := ex.complex 2
  obtain ⟨c⟩ := ex.closure
  obtain ⟨d,t,ht,A,hA⟩ := h.onChart ll ι c
  let lam := ι.symm.toRingHom.comp P.E.subtype
  obtain ⟨⟨V,hV⟩,_,e⟩ := ((loc P π hP).1 v).2.weilDeligne 2 lam c 2 d t ht
  have hc := det_coefficient (x := ptV k v) ι (e ι.symm (fun _ => rfl) V U hV hr)
  have forms := (Results.words.2.2.2.2.1 a ε r ll k k (RingEquiv.refl k)).1
  obtain ⟨hv, _, M, hM, hE⟩ := forms.places v
  have hv' : plE (RingEquiv.refl k) v = v := by
    apply HeightOneSpectrum.ext
    rw [hv]
    rfl
  have hs := hA.2 v
  unfold WeilDeligneDictionary.ptOf at hM
  rw [hv'] at hs hM
  have hi := hs V M hM hE hV
  have hm := det_cast hM (Ideal.absNorm v.asIdeal) (M.fl (ψ.fin v)) (by
    intro w hw
    obtain ⟨X,_,f⟩ := hi
    have hh := congrArg Matrix.det (f w)
    rw [det_mul,det_mul,hc] at hh
    have hf := (Ramification.geometric_iff (ptV k v) w.property).mp hw
    have ew : (⟨w.val⁻¹, Subgroup.subset_closure hf⟩ : (ptV k v).W)⁻¹ = w :=
      inv_inv w
    have d' := hd _ hf
    rw [ew] at d'
    rw [d'] at hh
    exact mul_right_cancel₀ (Units.ne_zero X.det) (hh.symm.trans (mul_comm _ _)))
  simpa [LocalFieldModel.fl] using hm (M.θ u) ((M.deg u).trans hu)

end NumberFieldES.Upstream
#print axioms NumberFieldES.Upstream.Linked.geometric_det
